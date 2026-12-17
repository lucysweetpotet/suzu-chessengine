using System;
using System.IO;
using System.Numerics;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Runtime.Intrinsics;
using System.Runtime.Intrinsics.Arm;
using System.Runtime.Intrinsics.X86;

namespace Suzu
{
    public sealed class SuzuNnue
    {
        public const int InputSize = 768;
        public int HiddenSize => _hidden;
        private int _hidden;
        public const int MaxPly = 128;

        public const int QA = 255;
        public const int QB = 64;
        public const int EvalScale = 400;

        private short[] _featureWeights;
        private short[] _featureBias;
        private short[] _outputWeights;
        private int[] _outputBias;
        private int _buckets = 1;
        public int OutputBuckets => _buckets;

        public bool Mirrored { get; private set; }
        private readonly int[] _flip = new int[(MaxPly + 1) * 2];

        public static readonly byte[] KbMagic = "SZNNKB01"u8.ToArray();
        public int InputBuckets { get; private set; } = 1;
        private readonly int[] _kingBucket = new int[64];
        private readonly int[] _kb = new int[(MaxPly + 1) * 2];

        private short[] _cacheAcc = Array.Empty<short>();
        private ulong[] _cacheBb = Array.Empty<ulong>();

        //lazy updates
        private enum PendingKind : byte { Copy, AddSub, AddSubSub, AddAddSubSub }
        private struct Pending
        {
            public PendingKind Kind;
            public int A1p, A1s, A2p, A2s, S1p, S1s, S2p, S2s;
        }
        private readonly Pending[] _pending = new Pending[MaxPly + 1];
        private readonly bool[] _ready = new bool[MaxPly + 1];

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public void Ensure(int ply)
        {
            if (!_ready[ply]) Materialize(ply);
        }

        private void Materialize(int ply)
        {
            int k = ply;
            while (k > 0 && !_ready[k]) k--;
            for (int j = k + 1; j <= ply; j++)
            {
                ref Pending p = ref _pending[j];
                switch (p.Kind)
                {
                    case PendingKind.Copy: ApplyCopy(j - 1, j); break;
                    case PendingKind.AddSub: ApplyAddSub(j - 1, j, p.A1p, p.A1s, p.S1p, p.S1s); break;
                    case PendingKind.AddSubSub: ApplyAddSubSub(j - 1, j, p.A1p, p.A1s, p.S1p, p.S1s, p.S2p, p.S2s); break;
                    default: ApplyAddAddSubSub(j - 1, j, p.A1p, p.A1s, p.A2p, p.A2s, p.S1p, p.S1s, p.S2p, p.S2s); break;
                }
                _ready[j] = true;
            }
        }

        public void CopyPly(int srcPly, int dstPly)
        {
            _pending[dstPly].Kind = PendingKind.Copy;
            _ready[dstPly] = false;
        }

        public void AddSub(int srcPly, int dstPly, int addPiece, int addSq, int subPiece, int subSq)
        {
            ref Pending p = ref _pending[dstPly];
            p.Kind = PendingKind.AddSub; p.A1p = addPiece; p.A1s = addSq; p.S1p = subPiece; p.S1s = subSq;
            _ready[dstPly] = false;
        }

        public void AddSubSub(int srcPly, int dstPly, int addPiece, int addSq,
                              int sub1Piece, int sub1Sq, int sub2Piece, int sub2Sq)
        {
            ref Pending p = ref _pending[dstPly];
            p.Kind = PendingKind.AddSubSub; p.A1p = addPiece; p.A1s = addSq;
            p.S1p = sub1Piece; p.S1s = sub1Sq; p.S2p = sub2Piece; p.S2s = sub2Sq;
            _ready[dstPly] = false;
        }

        public void AddAddSubSub(int srcPly, int dstPly, int add1Piece, int add1Sq, int add2Piece, int add2Sq,
                                 int sub1Piece, int sub1Sq, int sub2Piece, int sub2Sq)
        {
            ref Pending p = ref _pending[dstPly];
            p.Kind = PendingKind.AddAddSubSub; p.A1p = add1Piece; p.A1s = add1Sq; p.A2p = add2Piece; p.A2s = add2Sq;
            p.S1p = sub1Piece; p.S1s = sub1Sq; p.S2p = sub2Piece; p.S2s = sub2Sq;
            _ready[dstPly] = false;
        }
        public static readonly byte[] MirrorMagic = "SZNNHM01"u8.ToArray();

        private readonly int[] _pieceCount = new int[MaxPly + 1];

        private bool _shortMulSafe;

        private int _stride;
        private short[] _accStack;

        public bool IsLoaded { get; private set; }

        public SuzuNnue()
        {
            Allocate(256);
            IsLoaded = false;
        }

        private void Allocate(int hidden, int buckets = 1, int inputBuckets = 1)
        {
            _hidden = hidden;
            _buckets = buckets;
            InputBuckets = inputBuckets;
            int vecLen = Math.Max(1, Vector<short>.Count);
            _stride = hidden;
            if (_stride % vecLen != 0)
                _stride = ((_stride / vecLen) + 1) * vecLen;

            _featureWeights = new short[InputSize * inputBuckets * _stride];
            _cacheAcc = new short[2 * 2 * inputBuckets * _stride];
            _cacheBb = new ulong[2 * 2 * inputBuckets * 12];
            _featureBias = new short[_stride];
            _outputWeights = new short[buckets * 2 * _stride];
            _outputBias = new int[buckets];
            _accStack = new short[(MaxPly + 1) * 2 * _stride];
        }

        private static readonly int[] SupportedBuckets = { 1, 8 };

        private static (int hidden, int buckets) DetectLayout(long fileBytes, int inputs)
        {
            (int, int) found = (-1, -1);
            foreach (int b in SupportedBuckets)
            {
                long bytesPerNeuron = 2L * (inputs + 1 + 2 * b);
                long fixedBytes = 2L * b;
                if (fileBytes < bytesPerNeuron + fixedBytes) continue;
                long h = (fileBytes - fixedBytes) / bytesPerNeuron;
                long rem = fileBytes - (bytesPerNeuron * h + fixedBytes);
                if (h <= 0 || h % 8 != 0 || rem < 0 || rem >= 64) continue;
                if (found.Item1 >= 0) return (-1, -1);
                found = ((int)h, b);
            }
            return found;
        }

        public bool LoadWeights(string path)
        {
            if (string.IsNullOrWhiteSpace(path) || !File.Exists(path))
            {
                IsLoaded = false;
                return false;
            }
            return LoadFromBytes(File.ReadAllBytes(path));
        }

        public const string EmbeddedName = "suzu.net";

        public bool LoadEmbedded()
        {
            using var s = typeof(SuzuNnue).Assembly.GetManifestResourceStream(EmbeddedName);
            if (s == null)
            {
                IsLoaded = false;
                return false;
            }
            var ms = new MemoryStream();
            s.CopyTo(ms);
            return LoadFromBytes(ms.ToArray());
        }

        public bool LoadFromBytes(byte[] bytes)
        {
            bool mirrored = HasMirrorTrailer(bytes);
            int dataLength = mirrored ? bytes.Length - MirrorMagic.Length : bytes.Length;
            int inputBuckets = 1;
            Span<int> layout = stackalloc int[32];
            layout.Clear();
            if (HasKbTrailer(bytes))
            {
                mirrored = true;
                dataLength = bytes.Length - KbMagic.Length - 32;
                for (int i = 0; i < 32; i++)
                {
                    layout[i] = bytes[dataLength + i];
                    inputBuckets = Math.Max(inputBuckets, layout[i] + 1);
                }
            }
            int inputs = InputSize * inputBuckets;
            var (hidden, buckets) = DetectLayout(dataLength, inputs);
            if (hidden < 0)
            {
                IsLoaded = false;
                return false;
            }
            if (hidden != _hidden || buckets != _buckets || inputBuckets != InputBuckets) Allocate(hidden, buckets, inputBuckets);
            for (int sq = 0; sq < 64; sq++)
            {
                int f = sq & 7;
                _kingBucket[sq] = layout[(sq >> 3) * 4 + (f < 4 ? f : 7 - f)];
            }

            int H = HiddenSize;
            int totalShorts = inputs * H + H + buckets * 2 * H + buckets;
            ReadOnlySpan<short> src = MemoryMarshal.Cast<byte, short>(bytes.AsSpan(0, totalShorts * sizeof(short)));

            Array.Clear(_featureWeights);
            Array.Clear(_featureBias);
            Array.Clear(_outputWeights);

            int offset = 0;
            for (int f = 0; f < inputs; f++)
            {
                src.Slice(offset, H).CopyTo(_featureWeights.AsSpan(f * _stride, H));
                offset += H;
            }

            src.Slice(offset, H).CopyTo(_featureBias.AsSpan(0, H));
            offset += H;

            for (int b = 0; b < buckets; b++)
            {
                src.Slice(offset, H).CopyTo(_outputWeights.AsSpan(b * 2 * _stride, H));
                src.Slice(offset + H, H).CopyTo(_outputWeights.AsSpan(b * 2 * _stride + _stride, H));
                offset += 2 * H;
            }

            for (int b = 0; b < buckets; b++)
                _outputBias[b] = src[offset + b];

            _shortMulSafe = true;
            for (int i = 0; i < _outputWeights.Length; i++)
                if (Math.Abs((int)_outputWeights[i]) * QA > short.MaxValue) { _shortMulSafe = false; break; }

            Mirrored = mirrored;
            Array.Clear(_flip);
            Array.Clear(_kb);
            ResetRefreshCache();
            IsLoaded = true;
            return true;
        }

        public static bool HasKbTrailer(byte[] bytes)
            => bytes.Length > KbMagic.Length + 32
               && bytes.AsSpan(bytes.Length - KbMagic.Length).SequenceEqual(KbMagic);

        private void ResetRefreshCache()
        {
            int entries = 2 * 2 * InputBuckets;
            for (int e = 0; e < entries; e++)
                _featureBias.AsSpan(0, _stride).CopyTo(_cacheAcc.AsSpan(e * _stride, _stride));
            Array.Clear(_cacheBb);
        }

        public static bool HasMirrorTrailer(byte[] bytes)
            => bytes.Length > MirrorMagic.Length
               && bytes.AsSpan(bytes.Length - MirrorMagic.Length).SequenceEqual(MirrorMagic);

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        private int FlipFor(int kingSq0To63) => Mirrored && (kingSq0To63 & 7) >= 4 ? 7 : 0;

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        private int BucketBaseFor(int persp, int kingSq0To63)
            => InputBuckets == 1 ? 0 : _kingBucket[persp == 0 ? kingSq0To63 : kingSq0To63 ^ 56] * InputSize;

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public int MirrorRefreshPerspective(int piece0To11, int fromSq0To63, int toSq0To63)
        {
            if (!Mirrored || (piece0To11 != 5 && piece0To11 != 11)) return -1;
            int persp = piece0To11 == 5 ? 0 : 1;
            if (((fromSq0To63 & 7) >= 4) == ((toSq0To63 & 7) >= 4)
                && BucketBaseFor(persp, fromSq0To63) == BucketBaseFor(persp, toSq0To63)) return -1;
            return persp;
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        private int AccOffset(int ply, int perspective, int neuron = 0)
        {
            return ((ply * 2) + perspective) * _stride + neuron;
        }

        public void Refresh(int ply, ReadOnlySpan<(int pieceType0To11, int sq0To63)> activePieces)
        {
            _ready[ply] = true;
            RefreshPerspective(ply, 0, activePieces);
            RefreshPerspective(ply, 1, activePieces);
            _pieceCount[ply] = activePieces.Length;
        }

        public void RefreshPerspective(int ply, int persp, ReadOnlySpan<(int pieceType0To11, int sq0To63)> activePieces)
        {
            Ensure(ply);
            int ownKing = persp == 0 ? 5 : 11;
            int flip = 0, kb = 0;
            foreach (var (piece, sq) in activePieces)
                if (piece == ownKing) { flip = FlipFor(sq); kb = BucketBaseFor(persp, sq); break; }
            _flip[ply * 2 + persp] = flip;
            _kb[ply * 2 + persp] = kb;

            int accBase = AccOffset(ply, persp, 0);
            Span<ulong> cur = stackalloc ulong[12];
            cur.Clear();
            foreach (var (piece, sq) in activePieces)
                cur[piece] |= 1UL << sq;

            int entry = (persp * InputBuckets + kb / InputSize) * 2 + (flip != 0 ? 1 : 0);
            int cacheBase = entry * _stride;
            int bbBase = entry * 12;
            for (int p = 0; p < 12; p++)
            {
                ulong old = _cacheBb[bbBase + p];
                ulong add = cur[p] & ~old, rem = old & ~cur[p];
                while (add != 0)
                {
                    int sq = BitOperations.TrailingZeroCount(add); add &= add - 1;
                    AddFeature(_cacheAcc, cacheBase, kb + FeatureIndex(persp, p, sq ^ flip));
                }
                while (rem != 0)
                {
                    int sq = BitOperations.TrailingZeroCount(rem); rem &= rem - 1;
                    SubFeature(_cacheAcc, cacheBase, kb + FeatureIndex(persp, p, sq ^ flip));
                }
                _cacheBb[bbBase + p] = cur[p];
            }
            _cacheAcc.AsSpan(cacheBase, _stride).CopyTo(_accStack.AsSpan(accBase, _stride));
        }

        private void ApplyCopy(int srcPly, int dstPly)
        {
            int srcW = AccOffset(srcPly, 0, 0);
            int dstW = AccOffset(dstPly, 0, 0);
            _accStack.AsSpan(srcW, 2 * _stride).CopyTo(_accStack.AsSpan(dstW, 2 * _stride));
            _pieceCount[dstPly] = _pieceCount[srcPly];
            _flip[dstPly * 2] = _flip[srcPly * 2];
            _flip[dstPly * 2 + 1] = _flip[srcPly * 2 + 1];
            _kb[dstPly * 2] = _kb[srcPly * 2];
            _kb[dstPly * 2 + 1] = _kb[srcPly * 2 + 1];
        }

        //fused incremental updates

        private void ApplyAddSub(int srcPly, int dstPly, int addPiece, int addSq, int subPiece, int subSq)
        {
            ref short accRef = ref MemoryMarshal.GetArrayDataReference(_accStack);
            ref short wRef = ref MemoryMarshal.GetArrayDataReference(_featureWeights);
            _pieceCount[dstPly] = _pieceCount[srcPly];
            int f0 = _flip[dstPly * 2] = _flip[srcPly * 2];
            int f1 = _flip[dstPly * 2 + 1] = _flip[srcPly * 2 + 1];
            int kb0 = _kb[dstPly * 2] = _kb[srcPly * 2];
            int kb1 = _kb[dstPly * 2 + 1] = _kb[srcPly * 2 + 1];
            int src0 = AccOffset(srcPly, 0, 0), src1 = AccOffset(srcPly, 1, 0);
            int dst0 = AccOffset(dstPly, 0, 0), dst1 = AccOffset(dstPly, 1, 0);
            int a0 = (kb0 + FeatureIndex(0, addPiece, addSq ^ f0)) * _stride;
            int s0 = (kb0 + FeatureIndex(0, subPiece, subSq ^ f0)) * _stride;
            int a1 = (kb1 + FeatureIndex(1, addPiece, addSq ^ f1)) * _stride;
            int s1 = (kb1 + FeatureIndex(1, subPiece, subSq ^ f1)) * _stride;
            int step = Vector<short>.Count;
            for (int i = 0; i < _stride; i += step)
            {
                var v0 = Vector.LoadUnsafe(ref accRef, (nuint)(src0 + i))
                       + Vector.LoadUnsafe(ref wRef, (nuint)(a0 + i))
                       - Vector.LoadUnsafe(ref wRef, (nuint)(s0 + i));
                var v1 = Vector.LoadUnsafe(ref accRef, (nuint)(src1 + i))
                       + Vector.LoadUnsafe(ref wRef, (nuint)(a1 + i))
                       - Vector.LoadUnsafe(ref wRef, (nuint)(s1 + i));
                v0.StoreUnsafe(ref accRef, (nuint)(dst0 + i));
                v1.StoreUnsafe(ref accRef, (nuint)(dst1 + i));
            }
        }

        private void ApplyAddSubSub(int srcPly, int dstPly, int addPiece, int addSq,
                                    int sub1Piece, int sub1Sq, int sub2Piece, int sub2Sq)
        {
            ref short accRef = ref MemoryMarshal.GetArrayDataReference(_accStack);
            ref short wRef = ref MemoryMarshal.GetArrayDataReference(_featureWeights);
            _pieceCount[dstPly] = _pieceCount[srcPly] - 1;
            int f0 = _flip[dstPly * 2] = _flip[srcPly * 2];
            int f1 = _flip[dstPly * 2 + 1] = _flip[srcPly * 2 + 1];
            int kb0 = _kb[dstPly * 2] = _kb[srcPly * 2];
            int kb1 = _kb[dstPly * 2 + 1] = _kb[srcPly * 2 + 1];
            int src0 = AccOffset(srcPly, 0, 0), src1 = AccOffset(srcPly, 1, 0);
            int dst0 = AccOffset(dstPly, 0, 0), dst1 = AccOffset(dstPly, 1, 0);
            int a0 = (kb0 + FeatureIndex(0, addPiece, addSq ^ f0)) * _stride;
            int p0 = (kb0 + FeatureIndex(0, sub1Piece, sub1Sq ^ f0)) * _stride;
            int q0 = (kb0 + FeatureIndex(0, sub2Piece, sub2Sq ^ f0)) * _stride;
            int a1 = (kb1 + FeatureIndex(1, addPiece, addSq ^ f1)) * _stride;
            int p1 = (kb1 + FeatureIndex(1, sub1Piece, sub1Sq ^ f1)) * _stride;
            int q1 = (kb1 + FeatureIndex(1, sub2Piece, sub2Sq ^ f1)) * _stride;
            int step = Vector<short>.Count;
            for (int i = 0; i < _stride; i += step)
            {
                var v0 = Vector.LoadUnsafe(ref accRef, (nuint)(src0 + i))
                       + Vector.LoadUnsafe(ref wRef, (nuint)(a0 + i))
                       - Vector.LoadUnsafe(ref wRef, (nuint)(p0 + i))
                       - Vector.LoadUnsafe(ref wRef, (nuint)(q0 + i));
                var v1 = Vector.LoadUnsafe(ref accRef, (nuint)(src1 + i))
                       + Vector.LoadUnsafe(ref wRef, (nuint)(a1 + i))
                       - Vector.LoadUnsafe(ref wRef, (nuint)(p1 + i))
                       - Vector.LoadUnsafe(ref wRef, (nuint)(q1 + i));
                v0.StoreUnsafe(ref accRef, (nuint)(dst0 + i));
                v1.StoreUnsafe(ref accRef, (nuint)(dst1 + i));
            }
        }

        private void ApplyAddAddSubSub(int srcPly, int dstPly, int add1Piece, int add1Sq, int add2Piece, int add2Sq,
                                       int sub1Piece, int sub1Sq, int sub2Piece, int sub2Sq)
        {
            ref short accRef = ref MemoryMarshal.GetArrayDataReference(_accStack);
            ref short wRef = ref MemoryMarshal.GetArrayDataReference(_featureWeights);
            _pieceCount[dstPly] = _pieceCount[srcPly];
            for (int persp = 0; persp < 2; persp++)
            {
                int src = AccOffset(srcPly, persp, 0);
                int dst = AccOffset(dstPly, persp, 0);
                int f = _flip[dstPly * 2 + persp] = _flip[srcPly * 2 + persp];
                int kb = _kb[dstPly * 2 + persp] = _kb[srcPly * 2 + persp];
                int a1 = (kb + FeatureIndex(persp, add1Piece, add1Sq ^ f)) * _stride;
                int a2 = (kb + FeatureIndex(persp, add2Piece, add2Sq ^ f)) * _stride;
                int s1 = (kb + FeatureIndex(persp, sub1Piece, sub1Sq ^ f)) * _stride;
                int s2 = (kb + FeatureIndex(persp, sub2Piece, sub2Sq ^ f)) * _stride;
                int step = Vector<short>.Count;
                for (int i = 0; i < _stride; i += step)
                {
                    var v = Vector.LoadUnsafe(ref accRef, (nuint)(src + i))
                          + Vector.LoadUnsafe(ref wRef, (nuint)(a1 + i))
                          + Vector.LoadUnsafe(ref wRef, (nuint)(a2 + i))
                          - Vector.LoadUnsafe(ref wRef, (nuint)(s1 + i))
                          - Vector.LoadUnsafe(ref wRef, (nuint)(s2 + i));
                    v.StoreUnsafe(ref accRef, (nuint)(dst + i));
                }
            }
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        private static int FeatureIndex(int persp, int piece0To11, int sq0To63)
            => persp == 0 ? WhiteFeatureIndex(piece0To11, sq0To63) : BlackFeatureIndex(piece0To11, sq0To63);

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        private void AddFeature(short[] acc, int accStart, int featureIdx)
        {
            int wStart = featureIdx * _stride;
            int i = 0;
            int step = Vector<short>.Count;

            for (; i <= HiddenSize - step; i += step)
            {
                var vAcc = new Vector<short>(acc, accStart + i);
                var vFeat = new Vector<short>(_featureWeights, wStart + i);
                (vAcc + vFeat).CopyTo(acc, accStart + i);
            }

            for (; i < HiddenSize; i++)
            {
                acc[accStart + i] = (short)(acc[accStart + i] + _featureWeights[wStart + i]);
            }
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        private void SubFeature(short[] acc, int accStart, int featureIdx)
        {
            int wStart = featureIdx * _stride;
            int i = 0;
            int step = Vector<short>.Count;

            for (; i <= HiddenSize - step; i += step)
            {
                var vAcc = new Vector<short>(acc, accStart + i);
                var vFeat = new Vector<short>(_featureWeights, wStart + i);
                (vAcc - vFeat).CopyTo(acc, accStart + i);
            }

            for (; i < HiddenSize; i++)
            {
                acc[accStart + i] = (short)(acc[accStart + i] - _featureWeights[wStart + i]);
            }
        }

        public int Evaluate(int ply, bool whiteToMove)
        {
            Ensure(ply);
            int stmPersp = whiteToMove ? 0 : 1;
            int ntmPersp = whiteToMove ? 1 : 0;

            int stmBase = AccOffset(ply, stmPersp, 0);
            int ntmBase = AccOffset(ply, ntmPersp, 0);

            int bucket = 0;
            if (_buckets > 1)
            {
                int divisor = (32 + _buckets - 1) / _buckets;
                bucket = (_pieceCount[ply] - 2) / divisor;
                if (bucket < 0) bucket = 0; else if (bucket >= _buckets) bucket = _buckets - 1;
            }
            int wBase = bucket * 2 * _stride;

            long sum = Dot(stmBase, wBase) + Dot(ntmBase, wBase + _stride);

            long raw = (sum / QA) + _outputBias[bucket];
            return (int)((raw * EvalScale) / (QA * QB));
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        private long Dot(int accStart, int weightStart)
        {
            if (_shortMulSafe)
            {
                if (Avx2.IsSupported && HiddenSize % 16 == 0)
                    return DotAvx2(_accStack, accStart, _outputWeights, weightStart);
                if (AdvSimd.IsSupported && HiddenSize % 8 == 0)
                    return DotNeon(_accStack, accStart, _outputWeights, weightStart);
                return DotShortMul(_accStack, accStart, _outputWeights, weightStart);
            }
            return DotPerspective(_accStack, accStart, _outputWeights, weightStart);
        }

        private long DotAvx2(short[] acc, int accStart, short[] weights, int weightStart)
        {
            var zero = Vector256<short>.Zero;
            var max = Vector256.Create((short)QA);
            var sum = Vector256<int>.Zero;

            ref short aRef = ref MemoryMarshal.GetArrayDataReference(acc);
            ref short wRef = ref MemoryMarshal.GetArrayDataReference(weights);

            for (int i = 0; i < HiddenSize; i += 16)
            {
                var a = Vector256.LoadUnsafe(ref aRef, (nuint)(accStart + i));
                var w = Vector256.LoadUnsafe(ref wRef, (nuint)(weightStart + i));
                var c = Avx2.Min(Avx2.Max(a, zero), max);
                var cw = Avx2.MultiplyLow(c, w);
                sum = Avx2.Add(sum, Avx2.MultiplyAddAdjacent(cw, c));
            }

            return Vector256.Sum(sum);
        }

        private long DotNeon(short[] acc, int accStart, short[] weights, int weightStart)
        {
            var zero = Vector128<short>.Zero;
            var max = Vector128.Create((short)QA);
            var sum0 = Vector128<int>.Zero;
            var sum1 = Vector128<int>.Zero;

            ref short aRef = ref MemoryMarshal.GetArrayDataReference(acc);
            ref short wRef = ref MemoryMarshal.GetArrayDataReference(weights);

            for (int i = 0; i < HiddenSize; i += 8)
            {
                var a = Vector128.LoadUnsafe(ref aRef, (nuint)(accStart + i));
                var w = Vector128.LoadUnsafe(ref wRef, (nuint)(weightStart + i));
                var c = AdvSimd.Min(AdvSimd.Max(a, zero), max);
                var cw = AdvSimd.Multiply(c, w);
                sum0 = AdvSimd.MultiplyWideningLowerAndAdd(sum0, cw.GetLower(), c.GetLower());
                sum1 = AdvSimd.MultiplyWideningUpperAndAdd(sum1, cw, c);
            }

            return Vector128.Sum(sum0 + sum1);
        }

        private long DotShortMul(short[] acc, int accStart, short[] weights, int weightStart)
        {
            var vZero = Vector<short>.Zero;
            var vMax = new Vector<short>(QA);
            var vSum = Vector<int>.Zero;
            int step = Vector<short>.Count;
            int i = 0;
            for (; i <= HiddenSize - step; i += step)
            {
                var c = Vector.Min(Vector.Max(new Vector<short>(acc, accStart + i), vZero), vMax);
                var cw = c * new Vector<short>(weights, weightStart + i);
                Vector.Widen(c, out Vector<int> cLo, out Vector<int> cHi);
                Vector.Widen(cw, out Vector<int> cwLo, out Vector<int> cwHi);
                vSum += cLo * cwLo + cHi * cwHi;
            }
            long total = Vector.Sum(vSum);
            for (; i < HiddenSize; i++)
            {
                int c = Math.Clamp((int)acc[accStart + i], 0, QA);
                total += (long)c * c * weights[weightStart + i];
            }
            return total;
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        private long DotPerspective(short[] acc, int accStart, short[] weights, int weightStart)
        {
            var vZero = Vector<short>.Zero;
            var vMax = new Vector<short>(QA);
            var vAccSum = Vector<int>.Zero;

            int i = 0;
            int step = Vector<short>.Count;

            for (; i <= HiddenSize - step; i += step)
            {
                var vA = new Vector<short>(acc, accStart + i);
                var vW = new Vector<short>(weights, weightStart + i);

                var vClamped = Vector.Min(Vector.Max(vA, vZero), vMax);

                Vector.Widen(vClamped, out Vector<int> aLo, out Vector<int> aHi);
                Vector.Widen(vW, out Vector<int> wLo, out Vector<int> wHi);

                vAccSum += (aLo * aLo * wLo) + (aHi * aHi * wHi);
            }

            long total = 0;
            for (int lane = 0; lane < Vector<int>.Count; lane++)
                total += vAccSum[lane];

            for (; i < HiddenSize; i++)
            {
                int c = acc[accStart + i];
                if (c < 0) c = 0;
                else if (c > QA) c = QA;
                total += (long)(c * c) * weights[weightStart + i];
            }

            return total;
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static int WhiteFeatureIndex(int piece0To11, int sq0To63)
            => (piece0To11 * 64) + sq0To63;

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static int BlackFeatureIndex(int piece0To11, int sq0To63)
            => (((piece0To11 < 6 ? piece0To11 + 6 : piece0To11 - 6)) * 64) + (sq0To63 ^ 56);
    }
}
