using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Numerics;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Text;
using System.Threading;
using Suzu;
using Move = (int fromSq, int toSq, int promo);

namespace Suzu
{
    class Program
    {
        const int Empty = 0;
        const int WP = 1, WN = 2, WB = 3, WR = 4, WQ = 5, WK = 6;
        const int BP = 7, BN = 8, BB = 9, BR = 10, BQ = 11, BK = 12;
        const string pieceChars = ".PNBRQKpnbrqk";
        static readonly System.Diagnostics.Stopwatch clock = new System.Diagnostics.Stopwatch();
        static long deadlineMs;
        static bool timeUp;
        static long nodes;
        static long maxNodes;

        static volatile bool stopRequested;
        static volatile bool pondering;
        static long timeBase;
        static long ponderHardMs;
        static readonly object searchLock = new object();
        static int multiPv = 1;
        static List<Move> lastPv = new List<Move>();
        static readonly Random rng = new Random();

        static readonly SuzuNnue nnue = new SuzuNnue();
        static string nnuePath = "<embedded>";

        const int EP  = 64;
        const int CR  = 65;
        const int HMC = 66;

        static void LoadDefaultNet()
        {
            if (!nnue.LoadEmbedded())
            {
                Console.Error.WriteLine("Suzu: this build has no built-in net.");
                Environment.Exit(1);
            }
            nnuePath = "<embedded>";
        }

        static int NnueSq(int sq) => sq ^ 56;

        static void RefreshNnueFromBoard(int[] b, int ply)
        {
            Span<(int piece0To11, int sq0To63)> pieces = stackalloc (int, int)[32];
            int count = 0;
            for (int sq = 0; sq < 64; sq++)
            {
                int p = b[sq];
                if (p != Empty && count < 32)
                {
                    pieces[count++] = (p - 1, NnueSq(sq));
                }
            }
            nnue.Refresh(ply, pieces.Slice(0, count));
        }

        static void RefreshNnuePerspectiveFromBoard(int[] b, int ply, int persp)
        {
            Span<(int piece0To11, int sq0To63)> pieces = stackalloc (int, int)[32];
            int count = 0;
            for (int sq = 0; sq < 64; sq++)
            {
                int p = b[sq];
                if (p != Empty && count < 32)
                    pieces[count++] = (p - 1, NnueSq(sq));
            }
            nnue.RefreshPerspective(ply, persp, pieces.Slice(0, count));
        }

        static string SquareName(int square)
        {
            int row = square / 8;
            int col = square % 8;
            char file = (char)('a' + col);
            int rank = 8 - row;
            return file.ToString() + rank;
        }

        static int ParseSquare(string name)
        {
            int col = name[0] - 'a';
            int row = 8 - (name[1] - '0');
            return row * 8 + col;
        }

        static string MoveName(Move m)
        {
            string s = SquareName(m.fromSq) + SquareName(m.toSq);
            if (m.promo != 0) s += char.ToLower(pieceChars[m.promo]);
            return s;
        }

        static void SetupBoard(int[] board)
        {
            Array.Clear(board, 0, board.Length);
            board[CR] = 15;
            int[] backRank = { 4, 2, 3, 5, 6, 3, 2, 4 };

            for (int col = 0; col < 8; col++)
            {
                board[0 * 8 + col] = backRank[col] + 6;
                board[1 * 8 + col] = BP;
                board[6 * 8 + col] = WP;
                board[7 * 8 + col] = backRank[col];
            }
        }

        static readonly int[] KnightDr = { -2, -2, -1, -1, 1, 1, 2, 2 };
        static readonly int[] KnightDc = { -1, 1, -2, 2, -2, 2, -1, 1 };
        static readonly int[] KingDr   = { -1, -1, -1, 0, 0, 1, 1, 1 };
        static readonly int[] KingDc   = { -1, 0, 1, -1, 1, -1, 0, 1 };
        static readonly int[] RayDr = { -1, 1, 0, 0, -1, -1, 1, 1 };
        static readonly int[] RayDc = { 0, 0, -1, 1, -1, 1, -1, 1 };
        static readonly int[] Delta = { -8, 8, -1, 1, -9, -7, 7, 9 };

        static int[][] BuildStepTable(int[] dr, int[] dc)
        {
            var table = new int[64][];
            for (int sq = 0; sq < 64; sq++)
            {
                var list = new List<int>();
                for (int i = 0; i < dr.Length; i++)
                {
                    int r = sq / 8 + dr[i], c = sq % 8 + dc[i];
                    if (r >= 0 && r < 8 && c >= 0 && c < 8) list.Add(r * 8 + c);
                }
                table[sq] = list.ToArray();
            }
            return table;
        }

        static int[] BuildDist()
        {
            var d = new int[64 * 8];
            for (int sq = 0; sq < 64; sq++)
                for (int dir = 0; dir < 8; dir++)
                {
                    int steps = 0, r = sq / 8 + RayDr[dir], c = sq % 8 + RayDc[dir];
                    while (r >= 0 && r < 8 && c >= 0 && c < 8) { steps++; r += RayDr[dir]; c += RayDc[dir]; }
                    d[(sq << 3) + dir] = steps;
                }
            return d;
        }

        static readonly int[][] KnightDest = BuildStepTable(KnightDr, KnightDc);
        static readonly int[][] KingDest = BuildStepTable(KingDr, KingDc);
        static readonly int[] Dist = BuildDist();

        static ulong[] BuildLeaper(int[][] dest)
        {
            var t = new ulong[64];
            for (int sq = 0; sq < 64; sq++) foreach (int d in dest[sq]) t[sq] |= 1UL << d;
            return t;
        }

        static ulong[][] BuildPawnAttacks()
        {
            var t = new[] { new ulong[64], new ulong[64] };
            for (int sq = 0; sq < 64; sq++)
            {
                int r = sq >> 3, c = sq & 7;
                foreach (int dc in new[] { -1, 1 })
                {
                    if (c + dc < 0 || c + dc > 7) continue;
                    if (r > 0) t[0][sq] |= 1UL << ((r - 1) * 8 + c + dc);
                    if (r < 7) t[1][sq] |= 1UL << ((r + 1) * 8 + c + dc);
                }
            }
            return t;
        }

        static ulong[] BuildRays()
        {
            var t = new ulong[8 * 64];
            for (int sq = 0; sq < 64; sq++)
                for (int dir = 0; dir < 8; dir++)
                {
                    int to = sq;
                    for (int k = Dist[(sq << 3) + dir]; k > 0; k--) { to += Delta[dir]; t[dir * 64 + sq] |= 1UL << to; }
                }
            return t;
        }

        static readonly ulong[] KnightAttacks = BuildLeaper(KnightDest);
        static readonly ulong[] KingAttacks = BuildLeaper(KingDest);
        static readonly ulong[][] PawnAttacks = BuildPawnAttacks();
        static readonly ulong[] Rays = BuildRays();
        static readonly ulong[] QueenLines = BuildQueenLines();

        static readonly ulong[] RookMask = new ulong[64], BishopMask = new ulong[64];
        static readonly ulong[] RookMagic = new ulong[64], BishopMagic = new ulong[64];
        static readonly int[] RookShift = new int[64], BishopShift = new int[64];
        static readonly int[] RookOff = new int[64], BishopOff = new int[64];
        static readonly ulong[] SliderTable = BuildMagics();

        static ulong[] BuildMagics()
        {
            var table = new List<ulong>(110000);
            ulong rng = 0x9E3779B97F4A7C15UL;
            ulong Next() { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }
            var used = new ulong[4096];
            var epoch = new int[4096];
            var subs = new ulong[4096];
            var atts = new ulong[4096];
            int attempt = 0;
            for (int pass = 0; pass < 2; pass++)
            {
                bool rook = pass == 0;
                for (int sq = 0; sq < 64; sq++)
                {
                    ulong mask = 0;
                    for (int dir = rook ? 0 : 4; dir < (rook ? 4 : 8); dir++)
                    {
                        ulong ray = Rays[dir * 64 + sq];
                        if (ray == 0) continue;
                        bool pos = rook ? (dir & 1) == 1 : dir >= 6;
                        int last = pos ? 63 - BitOperations.LeadingZeroCount(ray) : BitOperations.TrailingZeroCount(ray);
                        mask |= ray & ~(1UL << last);
                    }
                    int bits = BitOperations.PopCount(mask);
                    int n = 0;
                    ulong sub = 0;
                    do
                    {
                        subs[n] = sub;
                        atts[n] = rook ? RookAttacksRay(sq, sub) : BishopAttacksRay(sq, sub);
                        n++;
                        sub = (sub - mask) & mask;
                    } while (sub != 0);
                    int shift = 64 - bits;
                    ulong magic;
                    while (true)
                    {
                        magic = Next() & Next() & Next();
                        if (BitOperations.PopCount((mask * magic) >> 56) < 6) continue;
                        attempt++;
                        bool ok = true;
                        for (int i = 0; i < n && ok; i++)
                        {
                            int idx = (int)((subs[i] * magic) >> shift);
                            if (epoch[idx] != attempt) { epoch[idx] = attempt; used[idx] = atts[i]; }
                            else if (used[idx] != atts[i]) ok = false;
                        }
                        if (ok) break;
                    }
                    int off = table.Count;
                    for (int i = 0; i < (1 << bits); i++) table.Add(0);
                    for (int i = 0; i < n; i++) table[off + (int)((subs[i] * magic) >> shift)] = atts[i];
                    if (rook) { RookMask[sq] = mask; RookMagic[sq] = magic; RookShift[sq] = shift; RookOff[sq] = off; }
                    else { BishopMask[sq] = mask; BishopMagic[sq] = magic; BishopShift[sq] = shift; BishopOff[sq] = off; }
                }
            }
            return table.ToArray();
        }

        static ulong[] BuildQueenLines()
        {
            var t = new ulong[64];
            for (int sq = 0; sq < 64; sq++) for (int dir = 0; dir < 8; dir++) t[sq] |= Rays[dir * 64 + sq];
            return t;
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        static ulong RayPos(int dir, int sq, ulong occ)
        {
            ulong ray = Rays[dir * 64 + sq];
            ulong blockers = ray & occ;
            if (blockers != 0) ray ^= Rays[dir * 64 + BitOperations.TrailingZeroCount(blockers)];
            return ray;
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        static ulong RayNeg(int dir, int sq, ulong occ)
        {
            ulong ray = Rays[dir * 64 + sq];
            ulong blockers = ray & occ;
            if (blockers != 0) ray ^= Rays[dir * 64 + (63 - BitOperations.LeadingZeroCount(blockers))];
            return ray;
        }

        static ulong RookAttacksRay(int sq, ulong occ)
            => RayNeg(0, sq, occ) | RayPos(1, sq, occ) | RayNeg(2, sq, occ) | RayPos(3, sq, occ);

        static ulong BishopAttacksRay(int sq, ulong occ)
            => RayNeg(4, sq, occ) | RayNeg(5, sq, occ) | RayPos(6, sq, occ) | RayPos(7, sq, occ);

        struct MagicEntry { public ulong Mask, Magic; public int Shift, Off; }
        static readonly MagicEntry[] RookM = PackMagics(RookMask, RookMagic, RookShift, RookOff);
        static readonly MagicEntry[] BishopM = PackMagics(BishopMask, BishopMagic, BishopShift, BishopOff);
        static MagicEntry[] PackMagics(ulong[] mask, ulong[] magic, int[] shift, int[] off)
        {
            var t = new MagicEntry[64];
            for (int i = 0; i < 64; i++) t[i] = new MagicEntry { Mask = mask[i], Magic = magic[i], Shift = shift[i], Off = off[i] };
            return t;
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        static ulong RookAttacks(int sq, ulong occ)
        {
            ref MagicEntry e = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(RookM), sq);
            return Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(SliderTable), e.Off + (int)(((occ & e.Mask) * e.Magic) >> e.Shift));
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        static ulong BishopAttacks(int sq, ulong occ)
        {
            ref MagicEntry e = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(BishopM), sq);
            return Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(SliderTable), e.Off + (int)(((occ & e.Mask) * e.Magic) >> e.Shift));
        }

        static bool SquareAttacked(int[] board, int sq, bool byWhite)
        {
            int o = byWhite ? 0 : 6;
            bool r = (PawnAttacks[byWhite ? 1 : 0][sq] & pieceBB[WP + o]) != 0
                  || (KnightAttacks[sq] & pieceBB[WN + o]) != 0
                  || (KingAttacks[sq] & pieceBB[WK + o]) != 0;
            if (!r)
            {
                ulong occ = occBB[2];
                ulong rq = pieceBB[WR + o] | pieceBB[WQ + o];
                ulong bq = pieceBB[WB + o] | pieceBB[WQ + o];
                r = (rq != 0 && (RookAttacks(sq, occ) & rq) != 0)
                 || (bq != 0 && (BishopAttacks(sq, occ) & bq) != 0);
            }
            return r;
        }

        static bool SquareAttackedMailbox(int[] board, int sq, bool byWhite)
        {
            int row = sq >> 3, col = sq & 7;
            int pawn   = byWhite ? WP : BP;
            int knight = byWhite ? WN : BN;
            int bishop = byWhite ? WB : BB;
            int rook   = byWhite ? WR : BR;
            int queen  = byWhite ? WQ : BQ;
            int king   = byWhite ? WK : BK;

            int pawnRow = byWhite ? row + 1 : row - 1;
            if (pawnRow >= 0 && pawnRow < 8)
            {
                int baseSq = (pawnRow << 3) + col;
                if (col > 0 && board[baseSq - 1] == pawn) return true;
                if (col < 7 && board[baseSq + 1] == pawn) return true;
            }

            foreach (int t in KnightDest[sq])
                if (board[t] == knight) return true;

            foreach (int t in KingDest[sq])
                if (board[t] == king) return true;

            for (int d = 0; d < 8; d++)
            {
                int to = sq, delta = Delta[d];
                for (int k = Dist[(sq << 3) + d]; k > 0; k--)
                {
                    to += delta;
                    int p = board[to];
                    if (p != 0)
                    {
                        if (p == queen || (d < 4 ? p == rook : p == bishop)) return true;
                        break;
                    }
                }
            }
            return false;
        }

        const int MaxMoves = 320;
        static readonly Move[][] moveBufs = MakeMoveBufs();
        static readonly long[][] scoreBufs = MakeScoreBufs();
        static Move[][] MakeMoveBufs() { var a = new Move[256][]; for (int i = 0; i < a.Length; i++) a[i] = new Move[MaxMoves]; return a; }
        static long[][] MakeScoreBufs() { var a = new long[256][]; for (int i = 0; i < a.Length; i++) a[i] = new long[MaxMoves]; return a; }

        static void AddPawnMove(Move[] mv, ref int n, int from, int to, bool promoRank, int off, bool capsOnly)
        {
            if (promoRank)
            {
                mv[n++] = (from, to, WQ + off);
                if (!capsOnly)
                {
                    mv[n++] = (from, to, WR + off);
                    mv[n++] = (from, to, WB + off);
                    mv[n++] = (from, to, WN + off);
                }
            }
            else mv[n++] = (from, to, 0);
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        static void AddTargets(Move[] mv, ref int n, int from, ulong targets)
        {
            while (targets != 0)
            {
                mv[n++] = (from, BitOperations.TrailingZeroCount(targets), 0);
                targets &= targets - 1;
            }
        }

        static int GenMoves(int[] b, bool white, Move[] mv, bool capsOnly)
        {
            int n = 0;
            int o = white ? 0 : 6;
            ulong own = occBB[white ? 0 : 1], enemy = occBB[white ? 1 : 0], occ = occBB[2];
            ulong targets = capsOnly ? enemy : ~own;
            int ep = b[EP];

            ulong[] pawnAtt = PawnAttacks[white ? 0 : 1];
            ulong epMask = (ep != 0 && (ep >> 3) == (white ? 2 : 5)) ? 1UL << ep : 0;
            int startRow = white ? 6 : 1;
            for (ulong bb = pieceBB[WP + o]; bb != 0; bb &= bb - 1)
            {
                int sq = BitOperations.TrailingZeroCount(bb);
                int to = white ? sq - 8 : sq + 8;
                if (to < 0 || to > 63) continue;
                bool promoRank = white ? to < 8 : to >= 56;
                if ((occ & (1UL << to)) == 0)
                {
                    if (promoRank) AddPawnMove(mv, ref n, sq, to, true, o, capsOnly);
                    else if (!capsOnly)
                    {
                        mv[n++] = (sq, to, 0);
                        if ((sq >> 3) == startRow)
                        {
                            int to2 = white ? to - 8 : to + 8;
                            if ((occ & (1UL << to2)) == 0) mv[n++] = (sq, to2, 0);
                        }
                    }
                }
                ulong att = pawnAtt[sq];
                for (ulong caps = att & enemy; caps != 0; caps &= caps - 1)
                    AddPawnMove(mv, ref n, sq, BitOperations.TrailingZeroCount(caps), promoRank, o, capsOnly);
                if ((att & epMask) != 0) mv[n++] = (sq, ep, 0);
            }

            for (ulong bb = pieceBB[WN + o]; bb != 0; bb &= bb - 1)
            {
                int sq = BitOperations.TrailingZeroCount(bb);
                AddTargets(mv, ref n, sq, KnightAttacks[sq] & targets);
            }
            for (ulong bb = pieceBB[WB + o]; bb != 0; bb &= bb - 1)
            {
                int sq = BitOperations.TrailingZeroCount(bb);
                AddTargets(mv, ref n, sq, BishopAttacks(sq, occ) & targets);
            }
            for (ulong bb = pieceBB[WR + o]; bb != 0; bb &= bb - 1)
            {
                int sq = BitOperations.TrailingZeroCount(bb);
                AddTargets(mv, ref n, sq, RookAttacks(sq, occ) & targets);
            }
            for (ulong bb = pieceBB[WQ + o]; bb != 0; bb &= bb - 1)
            {
                int sq = BitOperations.TrailingZeroCount(bb);
                AddTargets(mv, ref n, sq, (RookAttacks(sq, occ) | BishopAttacks(sq, occ)) & targets);
            }
            for (ulong bb = pieceBB[WK + o]; bb != 0; bb &= bb - 1)
            {
                int sq = BitOperations.TrailingZeroCount(bb);
                AddTargets(mv, ref n, sq, KingAttacks[sq] & targets);
                if (capsOnly) continue;
                if (white && sq == 60)
                {
                    if ((b[CR] & 1) != 0 && b[63] == WR && b[61] == 0 && b[62] == 0
                        && !SquareAttacked(b, 60, false) && !SquareAttacked(b, 61, false) && !SquareAttacked(b, 62, false))
                        mv[n++] = (60, 62, 0);
                    if ((b[CR] & 2) != 0 && b[56] == WR && b[57] == 0 && b[58] == 0 && b[59] == 0
                        && !SquareAttacked(b, 60, false) && !SquareAttacked(b, 59, false) && !SquareAttacked(b, 58, false))
                        mv[n++] = (60, 58, 0);
                }
                else if (!white && sq == 4)
                {
                    if ((b[CR] & 4) != 0 && b[7] == BR && b[5] == 0 && b[6] == 0
                        && !SquareAttacked(b, 4, true) && !SquareAttacked(b, 5, true) && !SquareAttacked(b, 6, true))
                        mv[n++] = (4, 6, 0);
                    if ((b[CR] & 8) != 0 && b[0] == BR && b[1] == 0 && b[2] == 0 && b[3] == 0
                        && !SquareAttacked(b, 4, true) && !SquareAttacked(b, 3, true) && !SquareAttacked(b, 2, true))
                        mv[n++] = (4, 2, 0);
                }
            }

            return n;
        }

        static List<Move> GenerateMoves(int[] board, bool whiteToMove)
        {
            InitKings(board);
            var buf = new Move[MaxMoves];
            int n = GenMoves(board, whiteToMove, buf, false);
            var list = new List<Move>(n);
            for (int i = 0; i < n; i++) list.Add(buf[i]);
            return list;
        }

        static List<Move> GenerateLegalMoves(int[] board, bool whiteToMove)
        {
            var pseudoMoves = GenerateMoves(board, whiteToMove);
            var legalMoves = new List<Move>();

            foreach (var move in pseudoMoves)
            {
                int[] copy = (int[])board.Clone();
                MakeMove(copy, move.fromSq, move.toSq, move.promo);

                if (!IsKingAttacked(copy, whiteToMove))
                {
                    legalMoves.Add(move);
                }
            }

            return legalMoves;
        }

        static bool IsKingAttacked(int[] board, bool white)
        {
            int king = white ? WK : BK;
            int kingSq = -1;

            for (int square = 0; square < 64; square++)
            {
                if (board[square] == king) kingSq = square;
            }

            if (kingSq == -1) return false;
            return SquareAttackedMailbox(board, kingSq, !white);
        }

        static void MakeMove(int[] board, int fromSq, int toSq, int promo = 0)
        {
            int piece = board[fromSq];
            bool isPawn = (piece == WP || piece == BP);
            bool isCapture = board[toSq] != 0;

            board[HMC] = (isPawn || isCapture) ? 0 : board[HMC] + 1;

            if (piece == WK) board[CR] &= ~(1 | 2);
            if (piece == BK) board[CR] &= ~(4 | 8);

            if (fromSq == 63 || toSq == 63) board[CR] &= ~1;
            if (fromSq == 56 || toSq == 56) board[CR] &= ~2;
            if (fromSq == 7 || toSq == 7) board[CR] &= ~4;
            if (fromSq == 0 || toSq == 0) board[CR] &= ~8;

            board[fromSq] = 0;

            if (isPawn && fromSq % 8 != toSq % 8 && board[toSq] == 0)
            {
                board[(fromSq / 8) * 8 + toSq % 8] = 0;
            }

            board[EP] = 0;
            if (isPawn && Math.Abs(toSq - fromSq) == 16)
            {
                board[EP] = (fromSq + toSq) / 2;
            }

            if (promo != 0) piece = promo;
            else
            {
                if (piece == WP && toSq / 8 == 0) piece = WQ;
                if (piece == BP && toSq / 8 == 7) piece = BQ;
            }

            board[toSq] = piece;

            if ((piece == WK || piece == BK) && Math.Abs(toSq - fromSq) == 2)
            {
                if (toSq > fromSq) { board[fromSq + 1] = board[fromSq + 3]; board[fromSq + 3] = 0; }
                else { board[fromSq - 1] = board[fromSq - 4]; board[fromSq - 4] = 0; }
            }
        }

        static bool TryFindMove(int[] board, string text, bool whiteToMove, out Move found)
        {
            found = default;
            if (text == null) return false;

            text = text.Trim().ToLower();
            if (text.Length < 4 || text.Length > 5) return false;

            if (text[0] < 'a' || text[0] > 'h' || text[1] < '1' || text[1] > '8') return false;
            if (text[2] < 'a' || text[2] > 'h' || text[3] < '1' || text[3] > '8') return false;

            int fromSq = ParseSquare(text.Substring(0, 2));
            int toSq = ParseSquare(text.Substring(2, 2));

            int promo = 0;
            if (text.Length == 5)
            {
                int idx = "?nbrq".IndexOf(text[4]);
                if (idx <= 0) return false;
                promo = idx + 1 + (whiteToMove ? 0 : 6);
            }
            int queen = whiteToMove ? WQ : BQ;

            foreach (var m in GenerateLegalMoves(board, whiteToMove))
            {
                if (m.fromSq == fromSq && m.toSq == toSq &&
                    (m.promo == promo || (text.Length == 4 && m.promo == queen) || (text.Length == 4 && m.promo == 0)))
                {
                    found = m;
                    return true;
                }
            }
            return false;
        }

        static readonly HashSet<ulong> gameHistory = new HashSet<ulong>();
        static readonly ulong[] path = new ulong[256];

        static ulong[] RandArray(int n, int seed, bool zeroFirst)
        {
            var r = new Random(seed);
            var a = new ulong[n];
            for (int i = 0; i < n; i++) a[i] = (ulong)r.NextInt64();
            if (zeroFirst) a[0] = 0;
            return a;
        }

        static readonly ulong[] zPiece = RandArray(13 * 64, 1, false);
        static readonly ulong[] zCR    = RandArray(16, 2, true);
        static readonly ulong[] zEP    = RandArray(64, 3, true);
        static readonly ulong zSide    = RandArray(1, 4, false)[0];

        static ulong ComputeHash(int[] b, bool whiteToMove)
        {
            ulong h = 0;
            for (int sq = 0; sq < 64; sq++)
                if (b[sq] != 0) h ^= zPiece[b[sq] * 64 + sq];
            h ^= zCR[b[CR]] ^ zEP[b[EP]];
            if (!whiteToMove) h ^= zSide;
            return h;
        }

        const int Contempt = 15;

        static readonly int[] values = { 0, 100, 320, 330, 500, 900, 20000, 100, 320, 330, 500, 900, 20000 };

        static int EvaluateSideToMove(int[] board, bool whiteToMove, int ply)
        {
            if (ply <= SuzuNnue.MaxPly) return nnue.Evaluate(ply, whiteToMove);
            int m = 0;
            for (int sq = 0; sq < 64; sq++)
            {
                int pc = board[sq];
                if (pc != Empty && pc != WK && pc != BK) m += pc <= 6 ? values[pc] : -values[pc];
            }
            return whiteToMove ? m : -m;
        }

        static int Evaluate(int[] board, bool whiteToMove = true)
        {
            RefreshNnueFromBoard(board, 0);
            int stmScore = nnue.Evaluate(0, whiteToMove);
            return whiteToMove ? stmScore : -stmScore;
        }

        static int SmallestAttackerBB(int[] b, int sq, bool byWhite, ulong occ)
        {
            int o = byWhite ? 0 : 6;
            ulong a = PawnAttacks[byWhite ? 1 : 0][sq] & pieceBB[WP + o] & occ;
            if (a != 0) return BitOperations.TrailingZeroCount(a);
            a = KnightAttacks[sq] & pieceBB[WN + o] & occ;
            if (a != 0) return BitOperations.TrailingZeroCount(a);

            int bishop = WB + o, rook = WR + o, queen = WQ + o;
            ulong bAtt = BishopAttacks(sq, occ), rAtt = RookAttacks(sq, occ);
            ulong cand = bAtt & pieceBB[bishop] & occ;
            if (cand != 0) { if ((cand & (cand - 1)) == 0) return BitOperations.TrailingZeroCount(cand); goto Scan; }
            cand = rAtt & pieceBB[rook] & occ;
            if (cand != 0) { if ((cand & (cand - 1)) == 0) return BitOperations.TrailingZeroCount(cand); goto Scan; }
            cand = (bAtt | rAtt) & pieceBB[queen] & occ;
            if (cand != 0) { if ((cand & (cand - 1)) == 0) return BitOperations.TrailingZeroCount(cand); goto Scan; }
            a = KingAttacks[sq] & pieceBB[WK + o] & occ;
            return a != 0 ? BitOperations.TrailingZeroCount(a) : -1;

        Scan:
            int queenSq = -1;
            for (int d = 4; d < 8; d++)
            {
                ulong blockers = Rays[d * 64 + sq] & occ;
                if (blockers == 0) continue;
                int t = d >= 6 ? BitOperations.TrailingZeroCount(blockers) : 63 - BitOperations.LeadingZeroCount(blockers);
                int p = b[t];
                if (p == bishop) return t;
                if (p == queen && queenSq < 0) queenSq = t;
            }
            for (int d = 0; d < 4; d++)
            {
                ulong blockers = Rays[d * 64 + sq] & occ;
                if (blockers == 0) continue;
                int t = (d & 1) == 1 ? BitOperations.TrailingZeroCount(blockers) : 63 - BitOperations.LeadingZeroCount(blockers);
                int p = b[t];
                if (p == rook) return t;
                if (p == queen && queenSq < 0) queenSq = t;
            }
            if (queenSq >= 0) return queenSq;

            a = KingAttacks[sq] & pieceBB[WK + o] & occ;
            return a != 0 ? BitOperations.TrailingZeroCount(a) : -1;
        }

        static int SEE(int[] b, Move m)
        {
            int from = m.fromSq, to = m.toSq;
            int attacker = b[from];
            int victim = b[to];
            bool side = attacker <= 6;

            Span<int> gain = stackalloc int[32];
            Span<int> remSq = stackalloc int[32];
            Span<int> remPiece = stackalloc int[32];
            int rem = 0;

            bool isEp = (attacker == WP || attacker == BP) && (from & 7) != (to & 7) && victim == 0;
            int vicVal = isEp ? 100 : values[victim];
            int onSqVal = m.promo != 0 ? values[m.promo] : values[attacker];

            gain[0] = m.promo != 0 ? vicVal + values[m.promo] - 100 : vicVal;

            ulong occ = occBB[2];
            remSq[rem] = from; remPiece[rem] = attacker; rem++;
            b[from] = 0; occ ^= 1UL << from;

            if (isEp)
            {
                int epSq = (from & ~7) | (to & 7);
                remSq[rem] = epSq; remPiece[rem] = b[epSq]; rem++;
                b[epSq] = 0; occ ^= 1UL << epSq;
            }

            int d = 1;
            while (d < 32 && rem < 32)
            {
                side = !side;
                int attSq = SmallestAttackerBB(b, to, side, occ);
                if (attSq < 0) break;

                int attPiece = b[attSq];
                gain[d] = onSqVal - gain[d - 1];
                if (Math.Max(-gain[d - 1], gain[d]) < 0) break;

                onSqVal = values[attPiece];
                remSq[rem] = attSq; remPiece[rem] = attPiece; rem++;
                b[attSq] = 0; occ ^= 1UL << attSq;
                d++;
            }

            for (int i = rem - 1; i >= 0; i--)
                b[remSq[i]] = remPiece[i];

            while (--d > 0)
                gain[d - 1] = -Math.Max(-gain[d - 1], gain[d]);

            return gain[0];
        }

        struct Undo
        {
            public int piece, captured, capSq, cr, ep, hmc, kw, kb;
            public ulong hash;
        }

        static readonly int[] kingPos = { -1, -1 };

        static readonly ulong[] pieceBB = new ulong[13];
        static readonly ulong[] occBB = new ulong[3];

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        static void BbToggle(int piece, int sq)
        {
            ulong m = 1UL << sq;
            pieceBB[piece] ^= m;
            occBB[piece <= 6 ? 0 : 1] ^= m;
            occBB[2] ^= m;
        }

        static void InitBitboards(int[] b)
        {
            Array.Clear(pieceBB);
            Array.Clear(occBB);
            for (int sq = 0; sq < 64; sq++)
                if (b[sq] != Empty) BbToggle(b[sq], sq);
        }

        static void InitKings(int[] b)
        {
            kingPos[0] = kingPos[1] = -1;
            for (int sq = 0; sq < 64; sq++)
            {
                if (b[sq] == WK) kingPos[0] = sq;
                else if (b[sq] == BK) kingPos[1] = sq;
            }
            InitBitboards(b);
        }

        static bool MayExposeKing(int[] b, Move m, bool white, bool inCheck)
        {
            if (inCheck) return true;
            int piece = b[m.fromSq];
            if (piece == WK || piece == BK) return true;
            if ((piece == WP || piece == BP) && (m.fromSq & 7) != (m.toSq & 7) && b[m.toSq] == Empty) return true;
            int ksq = kingPos[white ? 0 : 1];
            if (ksq < 0) return true;
            return (QueenLines[ksq] & (1UL << m.fromSq)) != 0;
        }

        static bool QuietGivesCheck(int[] b, Move m, bool white)
        {
            int from = m.fromSq, to = m.toSq;
            int piece = b[from];
            if ((piece == WK || piece == BK) && Math.Abs(to - from) == 2) return true;
            int ksq = kingPos[white ? 1 : 0];
            if (ksq < 0) return true;
            ulong fromB = 1UL << from, toB = 1UL << to;
            ulong occ = (occBB[2] & ~fromB) | toB;
            int o = white ? 0 : 6;
            ulong Moved(int p) => p == piece ? (pieceBB[p] & ~fromB) | toB : pieceBB[p];
            if ((PawnAttacks[white ? 1 : 0][ksq] & Moved(WP + o)) != 0) return true;
            if ((KnightAttacks[ksq] & Moved(WN + o)) != 0) return true;
            ulong q = Moved(WQ + o);
            ulong rq = Moved(WR + o) | q, bq = Moved(WB + o) | q;
            return (rq != 0 && (RookAttacks(ksq, occ) & rq) != 0)
                || (bq != 0 && (BishopAttacks(ksq, occ) & bq) != 0);
        }

        static bool InCheck(int[] b, bool white)
        {
            int ksq = kingPos[white ? 0 : 1];
            return ksq >= 0 && SquareAttacked(b, ksq, !white);
        }

        static void DoMove(int[] b, Move m, out Undo u, ref ulong h, int ply = -1)
        {
            int from = m.fromSq, to = m.toSq;
            int piece = b[from];

            u.piece = piece; u.captured = b[to]; u.capSq = to;
            u.cr = b[CR]; u.ep = b[EP]; u.hmc = b[HMC];
            u.kw = kingPos[0]; u.kb = kingPos[1];
            u.hash = h;

            bool updateNnue = ply >= 0 && (ply + 1) <= SuzuNnue.MaxPly;

            bool isPawn = (piece == WP || piece == BP);
            h ^= zCR[b[CR]] ^ zEP[b[EP]];

            if (piece == WK) b[CR] &= ~(1 | 2);
            if (piece == BK) b[CR] &= ~(4 | 8);
            if (from == 63 || to == 63) b[CR] &= ~1;
            if (from == 56 || to == 56) b[CR] &= ~2;
            if (from == 7 || to == 7) b[CR] &= ~4;
            if (from == 0 || to == 0) b[CR] &= ~8;

            h ^= zPiece[piece * 64 + from];
            b[from] = 0;
            BbToggle(piece, from);

            if (b[to] != 0)
            {
                h ^= zPiece[b[to] * 64 + to];
                BbToggle(b[to], to);
            }
            else if (isPawn && from % 8 != to % 8)
            {
                int cs = (from / 8) * 8 + to % 8;
                u.captured = b[cs]; u.capSq = cs;
                h ^= zPiece[b[cs] * 64 + cs];
                BbToggle(b[cs], cs);
                b[cs] = 0;
            }

            b[HMC] = (isPawn || u.captured != 0) ? 0 : b[HMC] + 1;

            b[EP] = 0;
            if (isPawn && Math.Abs(to - from) == 16) b[EP] = (from + to) / 2;

            int placed = piece;
            if (m.promo != 0) placed = m.promo;
            else
            {
                if (piece == WP && to / 8 == 0) placed = WQ;
                if (piece == BP && to / 8 == 7) placed = BQ;
            }
            b[to] = placed;
            BbToggle(placed, to);
            h ^= zPiece[placed * 64 + to];
            bool castled = false;
            int castleRook = Empty, castleRf = 0, castleRt = 0;

            if (piece == WK || piece == BK)
            {
                kingPos[piece == WK ? 0 : 1] = to;
                if (Math.Abs(to - from) == 2)
                {
                    int rf, rt;
                    if (to > from) { rf = from + 3; rt = from + 1; }
                    else { rf = from - 4; rt = from - 1; }
                    int rook = b[rf];
                    h ^= zPiece[rook * 64 + rf] ^ zPiece[rook * 64 + rt];
                    if (rook != Empty)
                    {
                        castled = true; castleRook = rook; castleRf = rf; castleRt = rt;
                        BbToggle(rook, rf); BbToggle(rook, rt);
                    }
                    b[rt] = rook; b[rf] = 0;
                }
            }

            if (updateNnue)
            {
                if (castled)
                    nnue.AddAddSubSub(ply, ply + 1,
                        placed - 1, NnueSq(to), castleRook - 1, NnueSq(castleRt),
                        piece - 1, NnueSq(from), castleRook - 1, NnueSq(castleRf));
                else if (u.captured != 0)
                    nnue.AddSubSub(ply, ply + 1,
                        placed - 1, NnueSq(to), piece - 1, NnueSq(from), u.captured - 1, NnueSq(u.capSq));
                else
                    nnue.AddSub(ply, ply + 1, placed - 1, NnueSq(to), piece - 1, NnueSq(from));

                int refreshPersp = nnue.MirrorRefreshPerspective(piece - 1, NnueSq(from), NnueSq(to));
                if (refreshPersp >= 0) RefreshNnuePerspectiveFromBoard(b, ply + 1, refreshPersp);
            }

            h ^= zCR[b[CR]] ^ zEP[b[EP]] ^ zSide;
        }

        static void UndoMove(int[] b, Move m, in Undo u)
        {
            int from = m.fromSq, to = m.toSq;

            BbToggle(b[to], to);
            b[to] = 0;
            b[from] = u.piece;
            BbToggle(u.piece, from);
            if (u.captured != 0) { b[u.capSq] = u.captured; BbToggle(u.captured, u.capSq); }

            if ((u.piece == WK || u.piece == BK) && Math.Abs(to - from) == 2)
            {
                int rt = to > from ? from + 1 : from - 1, rf = to > from ? from + 3 : from - 4;
                int rook = b[rt];
                if (rook != Empty) { BbToggle(rook, rt); BbToggle(rook, rf); }
                b[rf] = rook; b[rt] = 0;
            }

            b[CR] = u.cr; b[EP] = u.ep; b[HMC] = u.hmc;
            kingPos[0] = u.kw; kingPos[1] = u.kb;
        }

        struct TTEntry
        {
            public ulong key;
            public int score;
            public int move;
            public short depth;
            public byte flag;
            public byte age;
        }

        const int DefaultHashMb = 32, MaxHashMb = 32768;
        const int UciDefaultHashMb = 256;
        const int DefaultMoveOverheadMs = 50;
        static int moveOverheadMs = DefaultMoveOverheadMs;
        const string EngineVersion = "1.0.0";
        const int TT_EXACT = 0, TT_LOWER = 1, TT_UPPER = 2;
        static TTEntry[] tt = AllocTT(DefaultHashMb);
        static ulong TTMask = (ulong)tt.Length - 1;
        static int hashMb = DefaultHashMb;

        static TTEntry[] AllocTT(int mb)
        {
            long bytes = (long)Math.Clamp(mb, 1, MaxHashMb) << 20;
            long entries = 1;
            while (entries * 2 * Unsafe.SizeOf<TTEntry>() <= bytes) entries *= 2;
            return new TTEntry[entries];
        }

        static void SetHash(int mb)
        {
            mb = Math.Clamp(mb, 1, MaxHashMb);
            if (mb == hashMb) return;
            tt = null;
            GC.Collect();
            tt = AllocTT(mb);
            TTMask = (ulong)tt.Length - 1;
            hashMb = mb;
        }
        static byte ttAge;

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        static unsafe void TTPrefetch(ulong h)
        {
            if (System.Runtime.Intrinsics.X86.Sse.IsSupported)
                System.Runtime.Intrinsics.X86.Sse.Prefetch0(Unsafe.AsPointer(ref tt[(int)(h & TTMask)]));
        }

        static void TTStore(ulong h, int depth, int score, int flag, int move, int ply)
        {
            ref TTEntry e = ref tt[(int)(h & TTMask)];

            if (e.key != h && e.age == ttAge && e.depth > depth) return;

            if (move == 0 && e.key == h) move = e.move;

            if (score > MATE - 1000) score += ply;
            else if (score < -MATE + 1000) score -= ply;

            e.key = h; e.score = score; e.move = move;
            e.depth = (short)depth; e.flag = (byte)flag; e.age = ttAge;
        }

        static readonly int[] killers      = new int[256 * 2];
        static readonly int[] history      = new int[13 * 64];
        static readonly int[] counterMoves = new int[13 * 64];
        static readonly int[] evalStack    = new int[256];

        const int CorrSize = 16384, CorrGrain = 256, CorrMax = CorrGrain * 64;
        static readonly int[] pawnCorr     = new int[2 * CorrSize];

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        static int PawnCorrIndex(bool white)
        {
            ulong k = pieceBB[WP] * 0x9E3779B97F4A7C15UL ^ pieceBB[BP] * 0xC2B2AE3D27D4EB4FUL;
            k ^= k >> 29;
            return (white ? 0 : CorrSize) + (int)(k & (CorrSize - 1));
        }

        static int CorrectedEval(int[] b, bool white, int ply)
        {
            int raw = EvaluateSideToMove(b, white, ply);
            if (CorrHist == 0) return raw;
            return Math.Clamp(raw + pawnCorr[PawnCorrIndex(white)] / CorrGrain, -MATE + 1000, MATE - 1000);
        }

        static void UpdateCorr(bool white, int depth, int diff)
        {
            int idx = PawnCorrIndex(white);
            int w = Math.Min(depth + 1, 16);
            int v = (pawnCorr[idx] * (256 - w) + diff * CorrGrain * w) / 256;
            pawnCorr[idx] = Math.Clamp(v, -CorrMax, CorrMax);
        }

        static int[,] BuildLmr()
        {
            var t = new int[64, 64];
            FillLmr(t);
            return t;
        }

        static void FillLmr(int[,] t)
        {
            double lmrBase = LmrBase / 100.0, lmrDiv = LmrDiv / 100.0;
            for (int d = 1; d < 64; d++)
                for (int m = 1; m < 64; m++)
                    t[d, m] = Math.Max(1, (int)(lmrBase + Math.Log(d) * Math.Log(m) / lmrDiv));
        }

        //tunable search parameters
        static int RfpMarginImproving = 88, RfpMargin = 69, RfpMaxDepth = 6;
        static int NmpMinDepth = 2, NmpDeepDepth = 6;
        static int LmpBase = 6, LmpMaxDepth = 4;
        static int FpMargin = 117, FpMaxDepth = 5;
        static int LmrBase = 72, LmrDiv = 217;
        static int HistLmrDiv = 2897;
        static int AspDelta = 45;
        static int QsDeltaMargin = 273;
        static int NmpDynamic = 1, NmpEvalDiv = 190;
        static int SeeMaxDepth = 9;
        static int SeeQuietMargin = 58, SeeCapMargin = 26;
        static int IirMinDepth = 2;
        static int CapHist = 0, CapHistDiv = 8;
        static int TmNodes = 1, TmNodeBase = 150, TmNodeMul = 135;
        static readonly long[] rootMoveNodes = new long[1 << 16];
        static readonly int[] capHist = new int[13 * 64 * 7];
        static int CorrHist = 1;
        static int SingularExt = 1, SeMinDepth = 8, SeMargin = 3, SeTtDepthGap = 2;
        static int SeNegExt = 0;
        static readonly int[] excludedMove = new int[256];
        static int rootDepth;
        static readonly int[,] lmrTable = BuildLmr();

        sealed record TuneParam(string Name, Func<int> Get, Action<int> Set, int Min, int Max, double Step);

        static readonly TuneParam[] TuneParams =
        {
            new("RfpMarginImproving", () => RfpMarginImproving, v => RfpMarginImproving = v, 20, 200, 8),
            new("RfpMargin",          () => RfpMargin,          v => RfpMargin = v,          20, 200, 8),
            new("RfpMaxDepth",        () => RfpMaxDepth,        v => RfpMaxDepth = v,        1, 10, 0.5),
            new("NmpMinDepth",        () => NmpMinDepth,        v => NmpMinDepth = v,        1, 6, 0.5),
            new("NmpDeepDepth",       () => NmpDeepDepth,       v => NmpDeepDepth = v,       3, 12, 0.5),
            new("LmpBase",            () => LmpBase,            v => LmpBase = v,            1, 10, 0.5),
            new("LmpMaxDepth",        () => LmpMaxDepth,        v => LmpMaxDepth = v,        1, 8, 0.5),
            new("FpMargin",           () => FpMargin,           v => FpMargin = v,           30, 300, 10),
            new("FpMaxDepth",         () => FpMaxDepth,         v => FpMaxDepth = v,         1, 10, 0.5),
            new("LmrBase",            () => LmrBase,            v => { LmrBase = v; FillLmr(lmrTable); }, 0, 200, 8),
            new("LmrDiv",             () => LmrDiv,             v => { LmrDiv = v; FillLmr(lmrTable); }, 100, 400, 12),
            new("HistLmrDiv",         () => HistLmrDiv,         v => HistLmrDiv = v,         500, 12000, 300),
            new("AspDelta",           () => AspDelta,           v => AspDelta = v,           5, 150, 4),
            new("QsDeltaMargin",      () => QsDeltaMargin,      v => QsDeltaMargin = v,      0, 600, 20),
            new("NmpDynamic",         () => NmpDynamic,         v => NmpDynamic = v,         0, 1, 0.5),
            new("NmpEvalDiv",         () => NmpEvalDiv,         v => NmpEvalDiv = v,         50, 600, 20),
            new("SeeMaxDepth",        () => SeeMaxDepth,        v => SeeMaxDepth = v,        0, 12, 0.5),
            new("SeeQuietMargin",     () => SeeQuietMargin,     v => SeeQuietMargin = v,     10, 200, 6),
            new("SeeCapMargin",       () => SeeCapMargin,       v => SeeCapMargin = v,       5, 100, 3),
            new("IirMinDepth",        () => IirMinDepth,        v => IirMinDepth = v,        0, 10, 0.5),
            new("CorrHist",           () => CorrHist,           v => CorrHist = v,           0, 1, 0.5),
            new("SingularExt",        () => SingularExt,        v => SingularExt = v,        0, 1, 0.5),
            new("SeMinDepth",         () => SeMinDepth,         v => SeMinDepth = v,         4, 14, 0.5),
            new("SeMargin",           () => SeMargin,           v => SeMargin = v,           0, 10, 0.5),
            new("SeTtDepthGap",       () => SeTtDepthGap,       v => SeTtDepthGap = v,       1, 6, 0.5),
            new("SeNegExt",           () => SeNegExt,           v => SeNegExt = v,           0, 1, 0.5),
            new("CapHist",            () => CapHist,            v => CapHist = v,            0, 1, 0.5),
            new("CapHistDiv",         () => CapHistDiv,         v => CapHistDiv = v,         1, 64, 2),
            new("TmNodes",            () => TmNodes,            v => TmNodes = v,            0, 1, 0.5),
            new("TmNodeBase",         () => TmNodeBase,         v => TmNodeBase = v,         100, 250, 6),
            new("TmNodeMul",          () => TmNodeMul,          v => TmNodeMul = v,          50, 250, 6),
        };

        static bool TrySetTuneParam(string name, string value)
        {
            foreach (var t in TuneParams)
                if (t.Name.Equals(name, StringComparison.OrdinalIgnoreCase))
                {
                    if (int.TryParse(value, out int v)) t.Set(Math.Clamp(v, t.Min, t.Max));
                    return true;
                }
            return false;
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        static int CapIndex(int[] b, Move m)
        {
            if (m.promo != 0) return -1;
            int attacker = b[m.fromSq], victim = b[m.toSq];
            int vt;
            if (victim != 0) vt = victim > 6 ? victim - 6 : victim;
            else if ((attacker == WP || attacker == BP) && m.fromSq % 8 != m.toSq % 8) vt = 1;
            else return -1;
            return (attacker * 64 + m.toSq) * 7 + vt;
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        static int CapBonus(int[] b, Move m)
        {
            if (CapHist == 0) return 0;
            int idx = CapIndex(b, m);
            return idx < 0 ? 0 : capHist[idx] / CapHistDiv;
        }

        static void UpdateCapHist(int idx, int delta)
        {
            int h = capHist[idx];
            capHist[idx] = h + delta - h * Math.Abs(delta) / 16384;
        }

        static void UpdateHistory(int piece, int toSq, int delta)
        {
            int idx = piece * 64 + toSq;
            int h = history[idx];
            history[idx] = h + delta - h * Math.Abs(delta) / 16384;
        }

        static int Pack(Move m) => m.fromSq | (m.toSq << 6) | (m.promo << 12);

        static int ScoreMove(int[] b, Move m, int ttMove, int ply, int prevKey)
        {
            int packed = Pack(m);
            if (packed == ttMove) return 10_000_000;

            int attacker = b[m.fromSq];
            int victim = b[m.toSq];
            int type = attacker > 6 ? attacker - 6 : attacker;

            if (m.promo == WQ || m.promo == BQ) return 2_000_000 + (victim != 0 ? values[victim] : 0);

            if (victim != 0) return 1_000_000 + values[victim] * 16 - type + CapBonus(b, m);

            if ((attacker == WP || attacker == BP) && m.fromSq % 8 != m.toSq % 8)
                return 1_000_000 + 100 * 16 - 1 + CapBonus(b, m);

            if (m.promo != 0) return values[m.promo];

            if (packed == killers[ply * 2]) return 900_000;
            if (packed == killers[ply * 2 + 1]) return 800_000;
            if (prevKey != 0 && packed == counterMoves[prevKey]) return 750_000;
            return history[attacker * 64 + m.toSq];
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        static long SortKey(int score, Move m) => ((long)score << 16) | (long)(0xFFFF - Pack(m));

        static void PickNext(Move[] mv, long[] keys, int i, int count)
        {
            int best = i;
            ref long k0 = ref MemoryMarshal.GetArrayDataReference(keys);
            long bestKey = Unsafe.Add(ref k0, i);
            for (int j = i + 1; j < count; j++)
            {
                long kj = Unsafe.Add(ref k0, j);
                if (kj > bestKey) { bestKey = kj; best = j; }
            }
            if (best != i)
            {
                (mv[i], mv[best]) = (mv[best], mv[i]);
                keys[best] = keys[i]; keys[i] = bestKey;
            }
        }

        static bool HasNonPawn(int[] b, bool white)
        {
            int o = white ? 0 : 6;
            return (pieceBB[WN + o] | pieceBB[WB + o] | pieceBB[WR + o] | pieceBB[WQ + o]) != 0;
        }

        const int INF = 1000000;
        const int MATE = 100000;

        static bool ShouldStop()
        {
            if (timeUp) return true;
            if ((++nodes & 1023) == 0)
            {
                if (stopRequested) timeUp = true;
                else if (clock.ElapsedMilliseconds >= Volatile.Read(ref deadlineMs)) timeUp = true;
                else if (maxNodes > 0 && nodes >= maxNodes) timeUp = true;
            }
            return timeUp;
        }

        static bool IsNoisy(int[] board, Move m)
        {
            if (board[m.toSq] != 0) return true;
            if (m.promo == WQ || m.promo == BQ) return true;
            int p = board[m.fromSq];
            return (p == WP || p == BP) && m.fromSq % 8 != m.toSq % 8;
        }

        static int Negamax(int[] b, bool white, int depth, int alpha, int beta, int ply, ulong h, bool allowNull, int prevKey)
        {
            if (ShouldStop()) return 0;

            path[ply] = h;
            int drawScore = (ply % 2 == 0) ? -Contempt : Contempt;
            for (int i = ply - 2; i >= 0; i -= 2)
                if (path[i] == h) return drawScore;
            if (gameHistory.Count > 0 && gameHistory.Contains(h)) return drawScore;

            bool inCheck = InCheck(b, white);
            if (b[HMC] >= 100 && !inCheck) return drawScore;
            if (inCheck && ply < 100) depth++;

            if (depth <= 0) return Quiesce(b, white, alpha, beta, ply, h);
            if (ply >= 120) return EvaluateSideToMove(b, white, ply);

            bool isPv = beta - alpha > 1;
            int origAlpha = alpha;

            int excluded = excludedMove[ply];
            int ttMove = 0, ttScore = 0, ttDepth = -1, ttFlag = TT_UPPER;
            ref TTEntry e = ref tt[(int)(h & (ulong)TTMask)];
            if (e.key == h)
            {
                ttMove = e.move;
                ttScore = e.score; ttDepth = e.depth; ttFlag = e.flag;
                if (ttScore > MATE - 1000) ttScore -= ply;
                else if (ttScore < -MATE + 1000) ttScore += ply;
                if (!isPv && excluded == 0 && e.depth >= depth)
                {
                    int s = ttScore;
                    if (e.flag == TT_EXACT) return s;
                    if (e.flag == TT_LOWER && s > alpha) alpha = s;
                    else if (e.flag == TT_UPPER && s < beta) beta = s;
                    if (alpha >= beta) return s;
                }
            }

            if (IirMinDepth > 0 && depth >= IirMinDepth && ttMove == 0) depth--;

            int staticEval = inCheck ? -INF : CorrectedEval(b, white, ply);
            evalStack[ply] = staticEval;
            bool improving = !inCheck && ply >= 2 && evalStack[ply - 2] != -INF && staticEval > evalStack[ply - 2];

            int rfpMargin = (improving ? RfpMarginImproving : RfpMargin) * depth;
            if (!isPv && !inCheck && depth <= RfpMaxDepth && beta < MATE - 1000 && staticEval - rfpMargin >= beta)
                return staticEval;

            if (!isPv && allowNull && excluded == 0 && !inCheck && depth >= NmpMinDepth && beta < MATE - 1000 && staticEval >= beta && HasNonPawn(b, white))
            {
                int R = 3 + depth / 3 + Math.Min((staticEval - beta) / NmpEvalDiv, 3);
                int savedEp = b[EP];
                ulong h2 = h ^ zSide ^ zEP[savedEp];
                TTPrefetch(h2);
                b[EP] = 0;
                if ((ply + 1) <= SuzuNnue.MaxPly)
                    nnue.CopyPly(ply, ply + 1);
                int s = -Negamax(b, !white, depth - 1 - R, -beta, -beta + 1, ply + 1, h2, false, 0);
                b[EP] = savedEp;
                if (timeUp) return 0;
                if (s >= beta) return s >= MATE - 1000 ? beta : s;
            }

            int ttExt = 0;
            if (SingularExt != 0 && excluded == 0 && ttMove != 0 && depth >= SeMinDepth && ply < 2 * rootDepth
                && ttFlag != TT_UPPER && ttDepth >= depth - SeTtDepthGap && Math.Abs(ttScore) < MATE - 1000)
            {
                int singularBeta = ttScore - SeMargin * depth;
                excludedMove[ply] = ttMove;
                int s = Negamax(b, white, (depth - 1) / 2, singularBeta - 1, singularBeta, ply, h, false, prevKey);
                excludedMove[ply] = 0;
                if (timeUp) return 0;
                if (s < singularBeta) ttExt = 1;
                else if (!isPv && singularBeta >= beta) return singularBeta;
                else if (SeNegExt != 0 && ttScore >= beta) ttExt = -1;
                evalStack[ply] = staticEval;
            }

            Move[] mv = moveBufs[ply];
            long[] scores = scoreBufs[ply];
            int count = GenMoves(b, white, mv, false);
            for (int i = 0; i < count; i++) scores[i] = SortKey(ScoreMove(b, mv[i], ttMove, ply, prevKey), mv[i]);

            Span<int> quietPieces = stackalloc int[64];
            Span<int> quietTos = stackalloc int[64];
            Span<int> capTried = stackalloc int[32];
            int capCount = 0;
            int quietCount = 0;

            int best = -INF;
            int bestMove = 0;
            bool bestNoisy = false;
            int legal = 0;

            for (int i = 0; i < count; i++)
            {
                PickNext(mv, scores, i, count);
                Move m = mv[i];
                if (excluded != 0 && Pack(m) == excluded) continue;

                bool noisy = IsNoisy(b, m);
                bool isQuiet = !noisy && m.promo == 0;
                int mover = b[m.fromSq];
                int nextKey = mover * 64 + m.toSq;
                int capIdx = CapHist != 0 ? CapIndex(b, m) : -1;

                ulong h2 = h;
                bool mayExpose = MayExposeKing(b, m, white, inCheck);

                if (SeeMaxDepth > 0 && !isPv && !inCheck && legal >= 1 && depth <= SeeMaxDepth
                    && best > -MATE + 1000 && m.promo == 0 && mover != WK && mover != BK)
                {
                    int seeLimit = isQuiet ? -SeeQuietMargin * depth : -SeeCapMargin * depth * depth;
                    if (SEE(b, m) < seeLimit && !(isQuiet && QuietGivesCheck(b, m, white))) continue;
                }

                if (!mayExpose && legal >= 1 && isQuiet && !inCheck)
                {
                    int next = legal + 1;
                    bool preLmp = !isPv && depth <= LmpMaxDepth && next > LmpBase + depth * depth && best > -MATE + 1000;
                    bool preFp  = !isPv && depth <= FpMaxDepth && best > -MATE + 1000 && staticEval + FpMargin * depth <= alpha;
                    if ((preLmp || preFp) && !QuietGivesCheck(b, m, white))
                    {
                        legal = next; continue;
                    }
                }

                DoMove(b, m, out Undo u, ref h2, ply);
                TTPrefetch(h2);
                if (mayExpose && InCheck(b, white)) { UndoMove(b, m, in u); continue; }
                legal++;

                int score;

                if (legal == 1)
                {
                    int ext = ttExt != 0 && Pack(m) == ttMove ? ttExt : 0;
                    score = -Negamax(b, !white, depth - 1 + ext, -beta, -alpha, ply + 1, h2, true, nextKey);
                    if (ext < 0 && score > alpha)
                        score = -Negamax(b, !white, depth - 1, -beta, -alpha, ply + 1, h2, true, nextKey);
                }
                else
                {
                    int reduction = 0;
                    if (isQuiet && !inCheck)
                    {
                        bool canLmp = !isPv && depth <= LmpMaxDepth && legal > LmpBase + depth * depth && best > -MATE + 1000;
                        bool canFp  = !isPv && depth <= FpMaxDepth && best > -MATE + 1000 && staticEval + FpMargin * depth <= alpha;
                        bool canLmr = depth >= 3 && legal >= 4;

                        if ((canLmp || canFp || canLmr) && !InCheck(b, !white))
                        {
                            if (canLmp || canFp)
                            {
                                UndoMove(b, m, in u);
                                continue;
                            }

                            reduction = lmrTable[Math.Min(depth, 63), Math.Min(legal, 63)];
                            if (isPv && reduction > 1) reduction--;
                            if (!improving && !isPv) reduction++;
                            int pk = Pack(m);
                            if ((pk == killers[ply * 2] || pk == killers[ply * 2 + 1]) && reduction > 1) reduction--;
                            reduction -= Math.Clamp(history[mover * 64 + m.toSq] / HistLmrDiv, -2, 2);
                            reduction = Math.Max(reduction, 0);
                            reduction = Math.Min(reduction, depth - 2);
                        }
                    }

                    score = -Negamax(b, !white, depth - 1 - reduction, -alpha - 1, -alpha, ply + 1, h2, true, nextKey);
                    if (score > alpha && reduction > 0)
                        score = -Negamax(b, !white, depth - 1, -alpha - 1, -alpha, ply + 1, h2, true, nextKey);
                    if (score > alpha && score < beta)
                        score = -Negamax(b, !white, depth - 1, -beta, -alpha, ply + 1, h2, true, nextKey);
                }

                UndoMove(b, m, in u);
                if (timeUp) return 0;

                if (score > best)
                {
                    best = score;
                    bestMove = Pack(m);
                    bestNoisy = !isQuiet;
                }
                if (best > alpha) alpha = best;
                if (alpha >= beta)
                {
                    if (isQuiet)
                    {
                        int pk = Pack(m);
                        if (killers[ply * 2] != pk)
                        {
                            killers[ply * 2 + 1] = killers[ply * 2];
                            killers[ply * 2] = pk;
                        }
                        if (prevKey != 0) counterMoves[prevKey] = pk;
                        int bonus = Math.Min(depth * depth, 400);
                        UpdateHistory(mover, m.toSq, bonus);
                        for (int q = 0; q < quietCount; q++)
                            UpdateHistory(quietPieces[q], quietTos[q], -bonus);
                    }
                    if (CapHist != 0)
                    {
                        int cb = Math.Min(depth * depth, 400);
                        if (capIdx >= 0) UpdateCapHist(capIdx, cb);
                        for (int q = 0; q < capCount; q++) UpdateCapHist(capTried[q], -cb);
                    }
                    break;
                }

                if (isQuiet && quietCount < 64)
                {
                    quietPieces[quietCount] = mover;
                    quietTos[quietCount] = m.toSq;
                    quietCount++;
                }
                if (capIdx >= 0 && capCount < 32) capTried[capCount++] = capIdx;
            }

            if (legal == 0)
                return excluded != 0 ? alpha : (inCheck ? -MATE + ply : 0);
            if (excluded != 0) return best;

            int flag = best <= origAlpha ? TT_UPPER : (best >= beta ? TT_LOWER : TT_EXACT);
            TTStore(h, depth, best, flag, flag == TT_UPPER ? 0 : bestMove, ply);

            if (CorrHist != 0 && !inCheck && !bestNoisy && Math.Abs(best) < MATE - 1000
                && !(flag == TT_LOWER && best <= staticEval) && !(flag == TT_UPPER && best >= staticEval))
                UpdateCorr(white, depth, Math.Clamp(best - staticEval, -CorrMax / CorrGrain, CorrMax / CorrGrain));

            return best;
        }

        static int Quiesce(int[] b, bool white, int alpha, int beta, int ply, ulong h)
        {
            if (ShouldStop()) return 0;

            bool isPv = beta - alpha > 1;
            int origAlpha = alpha;

            int ttMove = 0;
            ref TTEntry e = ref tt[(int)(h & (ulong)TTMask)];
            if (e.key == h)
            {
                ttMove = e.move;
                if (!isPv)
                {
                    int s = e.score;
                    if (s > MATE - 1000) s -= ply;
                    else if (s < -MATE + 1000) s += ply;

                    if (e.flag == TT_EXACT) return s;
                    if (e.flag == TT_LOWER && s >= beta) return s;
                    if (e.flag == TT_UPPER && s <= alpha) return s;
                }
            }

            bool inCheck = InCheck(b, white);
            int standPat = inCheck ? -INF : CorrectedEval(b, white, ply);
            if (ply >= 250) return inCheck ? EvaluateSideToMove(b, white, ply) : standPat;
            if (!inCheck)
            {
                if (standPat >= beta) return standPat;
                if (standPat > alpha) alpha = standPat;
            }

            Move[] mv = moveBufs[ply];
            long[] scores = scoreBufs[ply];
            int count = GenMoves(b, white, mv, !inCheck);
            for (int i = 0; i < count; i++) scores[i] = SortKey(ScoreMove(b, mv[i], ttMove, ply, 0), mv[i]);

            int best = standPat;
            int bestMove = 0;
            int legal = 0;

            for (int i = 0; i < count; i++)
            {
                PickNext(mv, scores, i, count);
                Move m = mv[i];

                if (!inCheck && m.promo == 0)
                {
                    int victim = b[m.toSq];
                    int capVal = victim != 0 ? values[victim] : 100;
                    if (standPat + capVal + QsDeltaMargin < alpha) continue;

                    if (victim != 0 && values[b[m.fromSq]] > values[victim] && SEE(b, m) < 0)
                        continue;
                }

                ulong h2 = h;
                bool mayExpose = MayExposeKing(b, m, white, inCheck);
                DoMove(b, m, out Undo u, ref h2, ply);
                TTPrefetch(h2);
                if (mayExpose && InCheck(b, white)) { UndoMove(b, m, in u); continue; }
                legal++;

                int score = -Quiesce(b, !white, -beta, -alpha, ply + 1, h2);
                UndoMove(b, m, in u);
                if (timeUp) return 0;

                if (score > best)
                {
                    best = score;
                    if (score > alpha)
                    {
                        alpha = score;
                        bestMove = Pack(m);
                        if (alpha >= beta) break;
                    }
                }
            }

            if (inCheck && legal == 0) return -MATE + ply;

            int flag = best <= origAlpha ? TT_UPPER : (best >= beta ? TT_LOWER : TT_EXACT);
            TTStore(h, 0, best, flag, flag == TT_UPPER ? 0 : bestMove, ply);

            return best;
        }

        static Move rootBest;
        static bool rootFound;

        static int SearchRoot(int[] b, bool white, List<Move> moves, int depth, int alpha, int beta, ulong h)
        {
            rootFound = false;
            int best = -INF;

            for (int i = 0; i < moves.Count; i++)
            {
                Move m = moves[i];
                int nextKey = b[m.fromSq] * 64 + m.toSq;
                ulong h2 = h;
                long nodesBefore = nodes;
                DoMove(b, m, out Undo u, ref h2, 0);

                int score;
                if (i == 0)
                {
                    score = -Negamax(b, !white, depth - 1, -beta, -alpha, 1, h2, true, nextKey);
                }
                else
                {
                    score = -Negamax(b, !white, depth - 1, -alpha - 1, -alpha, 1, h2, true, nextKey);
                    if (score > alpha && score < beta)
                        score = -Negamax(b, !white, depth - 1, -beta, -alpha, 1, h2, true, nextKey);
                }

                UndoMove(b, m, in u);
                rootMoveNodes[Pack(m)] += nodes - nodesBefore;
                if (timeUp) return best;

                if (score > best) best = score;
                if (score > alpha)
                {
                    alpha = score;
                    rootBest = m;
                    rootFound = true;
                    if (alpha >= beta) break;
                }
            }

            return best;
        }

        static Move ChooseMove(int[] board, bool whiteToMove, int softMs = 1000, int hardMs = 1000, int maxDepth = 64, long nodeLimit = 0, bool quietOutput = false, List<Move> searchMoves = null)
        {
            var rootMoves = GenerateLegalMoves(board, whiteToMove);
            if (searchMoves != null && searchMoves.Count > 0)
            {
                var keep = rootMoves.FindAll(m => searchMoves.Exists(s => Pack(s) == Pack(m)));
                if (keep.Count > 0) rootMoves = keep;
            }
            lastPv = new List<Move>();
            if (rootMoves.Count == 0) return default;
            if (rootMoves.Count == 1 && !pondering) return rootMoves[0];
            OrderMoves(board, rootMoves);

            lock (searchLock)
            {
                clock.Restart();
                timeBase = 0;
                ponderHardMs = hardMs;
                deadlineMs = pondering ? long.MaxValue : hardMs;
            }
            maxNodes = nodeLimit;
            timeUp = false;
            nodes = 0;
            ttAge++;

            int[] work = (int[])board.Clone();
            InitKings(work);
            RefreshNnueFromBoard(work, 0);

            ulong rootHash = ComputeHash(work, whiteToMove);
            path[0] = rootHash;
            evalStack[0] = InCheck(work, whiteToMove) ? -INF : EvaluateSideToMove(work, whiteToMove, 0);

            Array.Clear(killers, 0, killers.Length);
            for (int i = 0; i < history.Length; i++) history[i] /= 2;
            for (int i = 0; i < capHist.Length; i++) capHist[i] /= 2;
            Array.Clear(rootMoveNodes, 0, rootMoveNodes.Length);

            Move best = rootMoves[0];
            Move prevBest = default;
            int prevScore = 0;
            int completedDepth = 0;
            int stability = 0;
            int lines = quietOutput ? 1 : Math.Min(multiPv, rootMoves.Count);
            int[] lineScore = new int[lines];

            for (int depth = 1; depth <= maxDepth; depth++)
            {
                int alpha = -INF, beta = INF, delta = AspDelta;
                if (depth >= 4) { alpha = prevScore - delta; beta = prevScore + delta; }

                int score;
                while (true)
                {
                    rootDepth = depth;
                    score = SearchRoot(work, whiteToMove, rootMoves, depth, alpha, beta, rootHash);
                    if (timeUp) break;

                    if (score <= alpha) alpha = Math.Max(-INF, alpha - delta);
                    else if (score >= beta) beta = Math.Min(INF, beta + delta);
                    else break;

                    delta *= 3;
                    if (delta > 800) { alpha = -INF; beta = INF; }
                }

                if (timeUp)
                {
                    if (rootFound) best = rootBest;
                    break;
                }

                int scoreDrop = depth >= 5 ? prevScore - score : 0;
                best = rootBest;
                prevScore = score;
                completedDepth = depth;

                if (best == prevBest) stability++;
                else { prevBest = best; stability = 0; }

                rootMoves.Remove(best);
                rootMoves.Insert(0, best);

                lineScore[0] = score;
                bool linesDone = true;
                for (int k = 1; k < lines; k++)
                {
                    int s = SearchRoot(work, whiteToMove, rootMoves.GetRange(k, rootMoves.Count - k), depth, -INF, INF, rootHash);
                    if (timeUp || !rootFound) { linesDone = false; break; }
                    Move mk = rootBest;
                    rootMoves.Remove(mk);
                    rootMoves.Insert(k, mk);
                    lineScore[k] = s;
                }

                if (!quietOutput && linesDone)
                {
                    PrintInfo(board, whiteToMove, depth, rootMoves, lineScore, lines);
                    InitKings(work);
                }
                if (!linesDone) break;

                if (score >= MATE - depth) break;

                if (nodeLimit == 0 && softMs < hardMs && !pondering)
                {
                    double scale = 1.0;
                    if (depth >= 6)
                    {
                        if (stability >= 4) scale *= 0.65;
                        else if (stability == 0) scale *= 1.30;
                        if (scoreDrop >= 30) scale *= 1.35;
                        if (TmNodes != 0 && nodes > 0)
                        {
                            double f = (double)rootMoveNodes[Pack(best)] / nodes;
                            scale *= (TmNodeBase / 100.0 - f) * (TmNodeMul / 100.0);
                        }
                    }
                    long limit = Math.Min((long)(softMs * scale), hardMs);
                    if (clock.ElapsedMilliseconds - Volatile.Read(ref timeBase) >= limit) break;
                }
            }

            rootBestScore = prevScore;
            return best;
        }

        static string ScoreString(int score) => Math.Abs(score) > MATE - 1000
            ? $"mate {(score > 0 ? (MATE - score + 1) / 2 : -(MATE + score + 1) / 2)}"
            : $"cp {score}";

        static List<Move> PvFromTT(int[] board, bool white, Move first, int maxLen)
        {
            var pv = new List<Move> { first };
            int[] b = (int[])board.Clone();
            var seen = new HashSet<ulong> { ComputeHash(b, white) };
            MakeMove(b, first.fromSq, first.toSq, first.promo);
            white = !white;
            while (pv.Count < maxLen)
            {
                ulong h = ComputeHash(b, white);
                if (!seen.Add(h)) break;
                TTEntry e = tt[(int)(h & TTMask)];
                if (e.key != h || e.move == 0) break;
                Move found = default;
                bool ok = false;
                foreach (var m in GenerateLegalMoves(b, white))
                    if (Pack(m) == e.move) { found = m; ok = true; break; }
                if (!ok) break;
                pv.Add(found);
                MakeMove(b, found.fromSq, found.toSq, found.promo);
                white = !white;
            }
            return pv;
        }

        static int HashFull()
        {
            int used = 0, n = Math.Min(1000, tt.Length);
            for (int i = 0; i < n; i++) if (tt[i].key != 0 && tt[i].age == ttAge) used++;
            return used * 1000 / n;
        }

        static void PrintInfo(int[] board, bool white, int depth, List<Move> rootMoves, int[] lineScore, int lines)
        {
            long ms = clock.ElapsedMilliseconds;
            long nps = ms > 0 ? nodes * 1000L / ms : 0;
            int hf = HashFull();
            var order = new int[lines];
            for (int k = 0; k < lines; k++) order[k] = k;
            Array.Sort(order, (x, y) => lineScore[y].CompareTo(lineScore[x]) != 0 ? lineScore[y].CompareTo(lineScore[x]) : x.CompareTo(y));
            var sb = new StringBuilder();
            for (int r = 0; r < lines; r++)
            {
                int k = order[r];
                var pv = PvFromTT(board, white, rootMoves[k], Math.Max(depth, 1) + 8);
                if (k == 0) lastPv = pv;
                sb.Append($"info depth {depth} multipv {r + 1} score {ScoreString(lineScore[k])} nodes {nodes} nps {nps} hashfull {hf} time {ms} pv");
                foreach (var m in pv) sb.Append(' ').Append(MoveName(m));
                sb.Append('\n');
            }
            Console.Write(sb.ToString());
            Console.Out.Flush();
        }

        static void OrderMoves(int[] board, List<Move> moves)
        {
            moves.Sort((a, b) =>
            {
                int c = MoveScore(board, b).CompareTo(MoveScore(board, a));
                return c != 0 ? c : Pack(a).CompareTo(Pack(b));
            });
        }

        static int MoveScore(int[] board, Move m)
        {
            int score = 0;
            int victim = board[m.toSq];
            int attacker = board[m.fromSq];
            if (victim != 0) score += 10 * values[victim] - values[attacker];
            if (m.promo != 0) score += values[m.promo];
            return score;
        }

        static string BoardToFen(int[] b, bool whiteToMove)
        {
            var sb = new StringBuilder();
            for (int r = 0; r < 8; r++)
            {
                int empty = 0;
                for (int c = 0; c < 8; c++)
                {
                    int p = b[r * 8 + c];
                    if (p == Empty) empty++;
                    else
                    {
                        if (empty > 0) { sb.Append(empty); empty = 0; }
                        sb.Append(pieceChars[p]);
                    }
                }
                if (empty > 0) sb.Append(empty);
                if (r < 7) sb.Append('/');
            }

            sb.Append(' ').Append(whiteToMove ? 'w' : 'b').Append(' ');

            int cr = b[CR];
            if (cr == 0) sb.Append('-');
            else
            {
                if ((cr & 1) != 0) sb.Append('K');
                if ((cr & 2) != 0) sb.Append('Q');
                if ((cr & 4) != 0) sb.Append('k');
                if ((cr & 8) != 0) sb.Append('q');
            }

            sb.Append(' ');
            sb.Append(b[EP] != 0 ? SquareName(b[EP]) : "-");
            sb.Append(' ').Append(b[HMC]).Append(" 1");
            return sb.ToString();
        }

        static void RunDatagen(string outPath, int numGames, long nodesPerMove = 8000)
        {
            int[] board = new int[67];
            var samples = new List<(string fen, int cpWhite, bool whiteToMove)>(256);

            using var writer = new StreamWriter(outPath, append: true);
            writer.NewLine = "\n";

            for (int g = 1; g <= numGames; g++)
            {
                SetupBoard(board);
                InitKings(board);
                bool white = true;
                samples.Clear();

                int randPlies = rng.Next(4, 9);
                double outcomeWhite = 0.5;
                bool ended = false;
                bool discard = false;

                for (int plyIdx = 0; plyIdx < 300; plyIdx++)
                {
                    var legal = GenerateLegalMoves(board, white);
                    if (legal.Count == 0)
                    {
                        if (IsKingAttacked(board, white))
                            outcomeWhite = white ? 0.0 : 1.0;
                        else
                            outcomeWhite = 0.5;
                        ended = true;
                        break;
                    }

                    if (board[HMC] >= 100)
                    {
                        outcomeWhite = 0.5;
                        ended = true;
                        break;
                    }

                    Move move;
                    int evalScore = 0;

                    if (plyIdx < randPlies)
                    {
                        move = legal[rng.Next(legal.Count)];
                    }
                    else
                    {
                        move = ChooseMove(board, white, softMs: 60000, hardMs: 60000, maxDepth: 24, nodeLimit: nodesPerMove, quietOutput: true);
                        if (legal.Count > 1)
                        {
                            if (plyIdx == randPlies && Math.Abs(rootBestScore) > 250)
                            {
                                discard = true;
                                break;
                            }
                            evalScore = white ? rootBestScore : -rootBestScore;
                            if (Math.Abs(rootBestScore) > 1500)
                            {
                                outcomeWhite = (white ? rootBestScore > 0 : rootBestScore < 0) ? 1.0 : 0.0;
                                ended = true;
                                break;
                            }
                            if (!InCheck(board, white) && board[move.toSq] == Empty && move.promo == 0)
                            {
                                samples.Add((BoardToFen(board, white), evalScore, white));
                            }
                        }
                    }

                    MakeMove(board, move.fromSq, move.toSq, move.promo);
                    InitKings(board);
                    white = !white;
                }

                if (discard)
                {
                    g--;
                    continue;
                }

                if (!ended) outcomeWhite = 0.5;

                foreach (var s in samples)
                {
                    writer.WriteLine(string.Format(CultureInfo.InvariantCulture, "{0} | {1} | {2:0.0}", s.fen, s.cpWhite, outcomeWhite));
                }

                writer.Flush();

                if (g % 25 == 0 || g == numGames)
                    Console.WriteLine($"Datagen: {g}/{numGames} games complete");
            }
        }

        static int rootBestScore;

        static long hashErrors, undoErrors;

        static long Perft(int[] b, bool white, int depth, int ply, ulong h, bool verify)
        {
            if (depth == 0) return 1;
            Move[] mv = moveBufs[ply];
            int n = GenMoves(b, white, mv, false);
            long total = 0;

            for (int i = 0; i < n; i++)
            {
                Move m = mv[i];
                ulong h2 = h;
                DoMove(b, m, out Undo u, ref h2);

                if (!InCheck(b, white))
                {
                    if (verify && h2 != ComputeHash(b, !white)) hashErrors++;
                    total += depth == 1 ? 1 : Perft(b, !white, depth - 1, ply + 1, h2, verify);
                }

                UndoMove(b, m, in u);
                if (verify && ComputeHash(b, white) != h) undoErrors++;
            }

            return total;
        }

        static void RunPerftDivide(int[] board, bool white, int depth)
        {
            int[] b = (int[])board.Clone();
            InitKings(b);
            ulong h = ComputeHash(b, white);
            var sw = System.Diagnostics.Stopwatch.StartNew();
            long total = 0;

            Move[] mv = moveBufs[0];
            int n = GenMoves(b, white, mv, false);
            for (int i = 0; i < n; i++)
            {
                Move m = mv[i];
                ulong h2 = h;
                DoMove(b, m, out Undo u, ref h2);
                if (!InCheck(b, white))
                {
                    long c = depth <= 1 ? 1 : Perft(b, !white, depth - 1, 1, h2, false);
                    total += c;
                    Console.WriteLine(MoveName(m) + ": " + c);
                }
                UndoMove(b, m, in u);
            }

            long ms = Math.Max(1, sw.ElapsedMilliseconds);
            Console.WriteLine();
            Console.WriteLine("Nodes searched: " + total);
            Console.WriteLine("Time: " + ms + " ms, " + (total * 1000 / ms) + " nps");
        }

        static void PerftSuite()
        {
            var tests = new (string name, string fen, int depth, long expected)[]
            {
                ("startpos", "rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1", 5, 4865609),
                ("kiwipete", "r3k2r/p1ppqpb1/bn2pnp1/3PN3/1p2P3/2N2Q1p/PPPBBPPP/R3K2R w KQkq - 0 1", 4, 4085603),
                ("position 3", "8/2p5/3p4/KP5r/1R3p1k/8/4P1P1/8 w - - 0 1", 5, 674624),
                ("position 4", "r3k2r/Pppp1ppp/1b3nbN/nP6/BBP1P3/q4N2/Pp1P2PP/R2Q1RK1 w kq - 0 1", 4, 422333),
                ("position 5", "rnbq1k1r/pp1Pbppp/2p5/8/2B5/8/PPP1NnPP/RNBQK2R w KQ - 1 8", 4, 2103487),
                ("position 6", "r4rk1/1pp1qppp/p1np1n2/2b1p1B1/2B1P1b1/P1NP1N2/1PP1QPPP/R4RK1 w - - 0 10", 4, 3894594),
            };

            bool allOk = true;
            long totalNodes = 0, totalMs = 0;

            foreach (var t in tests)
            {
                int[] b = new int[67];
                if (!SetFen(b, t.fen.Split(' '), out bool white)) { Console.WriteLine(t.name + ": bad FEN"); allOk = false; continue; }
                InitKings(b);
                ulong h = ComputeHash(b, white);

                hashErrors = undoErrors = 0;
                Perft(b, white, Math.Min(3, t.depth), 0, h, true);

                var sw = System.Diagnostics.Stopwatch.StartNew();
                long nodes = Perft(b, white, t.depth, 0, h, false);
                long ms = Math.Max(1, sw.ElapsedMilliseconds);
                totalNodes += nodes; totalMs += ms;

                bool ok = nodes == t.expected && hashErrors == 0 && undoErrors == 0;
                allOk &= ok;
                Console.WriteLine($"{(ok ? "OK  " : "FAIL")} {t.name,-10} depth {t.depth}: {nodes} (expected {t.expected})  " +
                                  $"hashErr={hashErrors} undoErr={undoErrors}  {ms} ms, {nodes * 1000 / ms} nps");
            }

            Console.WriteLine();
            Console.WriteLine(allOk ? "All perft checks passed." : "SOME CHECKS FAILED.");
            Console.WriteLine($"Overall: {totalNodes * 1000 / Math.Max(1, totalMs)} nps (move generation + make/unmake only)");
        }

        static Thread searchThread;

        static void StopSearch()
        {
            if (searchThread == null) return;
            stopRequested = true;
            searchThread.Join();
            searchThread = null;
            pondering = false;
        }

        static void UciLoop()
        {
            LoadDefaultNet();
            SetHash(UciDefaultHashMb);

            int[] board = new int[67];
            SetupBoard(board);
            bool whiteToMove = true;

            string line;
            while ((line = Console.ReadLine()) != null)
            {
                string[] parts = line.Trim().Split(' ', StringSplitOptions.RemoveEmptyEntries);
                if (parts.Length == 0) continue;

                if (parts[0] == "ponderhit")
                {
                    lock (searchLock)
                    {
                        if (pondering)
                        {
                            timeBase = clock.ElapsedMilliseconds;
                            Volatile.Write(ref deadlineMs, timeBase + ponderHardMs);
                            pondering = false;
                        }
                    }
                    continue;
                }
                if (parts[0] != "isready") StopSearch();
                if (parts[0] == "stop") continue;

                if (parts[0] == "uci")
                {
                    Console.WriteLine($"id name Suzu {EngineVersion}");
                    Console.WriteLine("id author lucysweetpotet");
                    Console.WriteLine($"option name EvalFile type string default {nnuePath}");
                    Console.WriteLine($"option name Hash type spin default {UciDefaultHashMb} min 1 max {MaxHashMb}");
                    Console.WriteLine($"option name Move Overhead type spin default {DefaultMoveOverheadMs} min 0 max 5000");
                    Console.WriteLine("option name Threads type spin default 1 min 1 max 1");
                    Console.WriteLine("option name MultiPV type spin default 1 min 1 max 256");
                    Console.WriteLine("option name Ponder type check default false");
                    Console.WriteLine("option name Clear Hash type button");
                    Console.WriteLine("uciok");
                }
                else if (parts[0] == "setoption")
                {
                    int nameIdx = Array.IndexOf(parts, "name");
                    int valIdx = Array.IndexOf(parts, "value");
                    if (nameIdx >= 0 && valIdx < 0 && parts.Length > nameIdx + 1)
                    {
                        string btn = string.Join(" ", parts[(nameIdx + 1)..]);
                        if (btn.Equals("Clear Hash", StringComparison.OrdinalIgnoreCase))
                            Array.Clear(tt, 0, tt.Length);
                    }
                    else if (nameIdx >= 0 && valIdx > nameIdx + 1)
                    {
                        string optName = string.Join(" ", parts[(nameIdx + 1)..valIdx]);
                        string optVal = string.Join(" ", parts[(valIdx + 1)..]);
                        if (TrySetTuneParam(optName, optVal)) { }
                        else if (optName.Equals("MultiPV", StringComparison.OrdinalIgnoreCase))
                        {
                            if (int.TryParse(optVal, out int mpv)) multiPv = Math.Clamp(mpv, 1, 256);
                        }
                        else if (optName.Equals("Hash", StringComparison.OrdinalIgnoreCase))
                        {
                            if (int.TryParse(optVal, out int mb)) SetHash(mb);
                        }
                        else if (optName.Equals("Move Overhead", StringComparison.OrdinalIgnoreCase))
                        {
                            if (int.TryParse(optVal, out int mo)) moveOverheadMs = Math.Clamp(mo, 0, 5000);
                        }
                        else if (optName.Equals("EvalFile", StringComparison.OrdinalIgnoreCase))
                        {
                            bool ok;
                            try { ok = nnue.LoadWeights(optVal); }
                            catch (Exception) { ok = false; }
                            if (ok) nnuePath = optVal;
                            else if (nnue.LoadEmbedded()) nnuePath = "<embedded>";
                            Console.WriteLine(ok
                                ? $"info string NNUE loaded: {nnuePath} (hidden {nnue.HiddenSize}, output buckets {nnue.OutputBuckets}{(nnue.InputBuckets > 1 ? $", king buckets {nnue.InputBuckets}" : "")}{(nnue.Mirrored ? ", mirrored" : "")})"
                                : $"info string could not load {optVal}, using the built-in net");
                        }
                    }
                }
                else if (parts[0] == "isready")
                {
                    Console.WriteLine("readyok");
                }
                else if (parts[0] == "ucinewgame")
                {
                    gameHistory.Clear();
                    Array.Clear(tt, 0, tt.Length);
                    Array.Clear(history, 0, history.Length);
                    Array.Clear(counterMoves, 0, counterMoves.Length);
                    Array.Clear(pawnCorr, 0, pawnCorr.Length);
                    Array.Clear(capHist, 0, capHist.Length);
                    SetupBoard(board);
                    whiteToMove = true;
                }
                else if (parts[0] == "position")
                {
                    gameHistory.Clear();

                    int movesIndex = Array.IndexOf(parts, "moves");
                    int end = movesIndex >= 0 ? movesIndex : parts.Length;

                    if (parts.Length > 1 && parts[1] == "fen")
                    {
                        string[] fen = parts[2..Math.Max(2, end)];
                        if (!SetFen(board, fen, out whiteToMove))
                        {
                            SetupBoard(board);
                            whiteToMove = true;
                        }
                    }
                    else
                    {
                        SetupBoard(board);
                        whiteToMove = true;
                    }

                    if (movesIndex >= 0)
                    {
                        for (int i = movesIndex + 1; i < parts.Length; i++)
                        {
                            gameHistory.Add(ComputeHash(board, whiteToMove));
                            if (TryFindMove(board, parts[i], whiteToMove, out Move pm))
                                MakeMove(board, pm.fromSq, pm.toSq, pm.promo);
                            whiteToMove = !whiteToMove;
                        }
                    }
                }
                else if (parts[0] == "perft" && parts.Length > 1)
                {
                    if (int.TryParse(parts[1], out int pd) && pd > 0) RunPerftDivide(board, whiteToMove, pd);
                }
                else if (parts[0] == "go" && parts.Length > 2 && parts[1] == "perft")
                {
                    if (int.TryParse(parts[2], out int pd) && pd > 0) RunPerftDivide(board, whiteToMove, pd);
                }
                else if (parts[0] == "go")
                {
                    int wtime = 0, btime = 0, winc = 0, binc = 0, movetime = 0, goDepth = 0, movesToGo = 0;
                    long goNodes = 0;
                    bool infinite = false, ponder = false;
                    List<Move> searchMoves = null;
                    for (int i = 1; i < parts.Length; i++)
                    {
                        string next = i + 1 < parts.Length ? parts[i + 1] : "";
                        if (parts[i] == "wtime") int.TryParse(next, out wtime);
                        else if (parts[i] == "btime") int.TryParse(next, out btime);
                        else if (parts[i] == "winc") int.TryParse(next, out winc);
                        else if (parts[i] == "binc") int.TryParse(next, out binc);
                        else if (parts[i] == "movetime") int.TryParse(next, out movetime);
                        else if (parts[i] == "movestogo") int.TryParse(next, out movesToGo);
                        else if (parts[i] == "depth") int.TryParse(next, out goDepth);
                        else if (parts[i] == "nodes") long.TryParse(next, out goNodes);
                        else if (parts[i] == "infinite") infinite = true;
                        else if (parts[i] == "ponder") ponder = true;
                        else if (parts[i] == "searchmoves")
                        {
                            searchMoves = new List<Move>();
                            while (i + 1 < parts.Length && TryFindMove(board, parts[i + 1], whiteToMove, out Move sm))
                            {
                                searchMoves.Add(sm);
                                i++;
                            }
                        }
                    }

                    int myTime = whiteToMove ? wtime : btime;
                    int myInc = whiteToMove ? winc : binc;

                    int softMs, hardMs;
                    if (movetime > 0)
                    {
                        softMs = hardMs = Math.Max(movetime, 20);
                    }
                    else if (myTime > 0)
                    {
                        int safeMax = Math.Max(20, myTime - moveOverheadMs);
                        int div = movesToGo > 0 ? Math.Clamp(movesToGo + 1, 2, 28) : 28;
                        softMs = Math.Min(myTime / div + myInc * 3 / 4, safeMax / 3);
                        hardMs = Math.Min(softMs * 3, safeMax / 2);
                        softMs = Math.Max(softMs, 15);
                        hardMs = Math.Max(hardMs, softMs);
                    }
                    else if (goDepth > 0 || goNodes > 0 || infinite)
                    {
                        softMs = hardMs = 86_400_000;
                    }
                    else
                    {
                        softMs = hardMs = 1000;
                    }

                    int maxDepth = goDepth > 0 ? Math.Min(goDepth, 64) : 64;
                    int[] searchBoard = (int[])board.Clone();
                    bool searchWhite = whiteToMove;
                    stopRequested = false;
                    pondering = infinite || ponder;
                    searchThread = new Thread(() =>
                    {
                        var m = ChooseMove(searchBoard, searchWhite, softMs, hardMs, maxDepth, goNodes, false, searchMoves);
                        while (pondering && !stopRequested) Thread.Sleep(1);
                        if (m == default)
                        {
                            bool mated = IsKingAttacked(searchBoard, searchWhite);
                            Console.WriteLine($"info depth 0 score {(mated ? "mate 0" : "cp 0")}");
                            Console.WriteLine("bestmove 0000");
                        }
                        else
                        {
                            var pv = lastPv;
                            string pm = pv.Count >= 2 && pv[0] == m ? " ponder " + MoveName(pv[1]) : "";
                            Console.WriteLine("bestmove " + MoveName(m) + pm);
                        }
                        Console.Out.Flush();
                    }, 256 << 20);
                    searchThread.Start();
                }
                else if (parts[0] == "bench")
                {
                    int bd = parts.Length > 1 && int.TryParse(parts[1], out int x) && x > 0 ? x : 10;
                    RunBench(bd);
                }
                else if (parts[0] == "quit")
                {
                    Console.Out.Flush();
                    Environment.Exit(0);
                }
            }
            StopSearch();
        }

        static readonly string[] BenchFens =
        {
            "rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1",
            "r3k2r/p1ppqpb1/bn2pnp1/3PN3/1p2P3/2N2Q1p/PPPBBPPP/R3K2R w KQkq - 0 1",
            "8/2p5/3p4/KP5r/1R3p1k/8/4P1P1/8 w - - 0 1",
            "r3k2r/Pppp1ppp/1b3nbN/nP6/BBP1P3/q4N2/Pp1P2PP/R2Q1RK1 w kq - 0 1",
            "rnbq1k1r/pp1Pbppp/2p5/8/2B5/8/PPP1NnPP/RNBQK2R w KQ - 1 8",
            "r4rk1/1pp1qppp/p1np1n2/2b1p1B1/2B1P1b1/P1NP1N2/1PP1QPPP/R4RK1 w - - 0 10",
            "r1bq1rk1/pp2bppp/2n1pn2/2pp4/3P4/2PBPN2/PP1N1PPP/R1BQ1RK1 w - - 0 9",
            "rnbqkb1r/ppp1pppp/5n2/3p4/3P4/5N2/PPP1PPPP/RNBQKB1R w KQkq - 2 3",
            "r2qk2r/ppp2ppp/2n1bn2/2bpp3/4P3/2PP1N2/PP1NBPPP/R1BQK2R w KQkq - 0 7",
            "r1b2rk1/2q1bppp/p2p1n2/np2p3/3PP3/5N1P/PPBN1PP1/R1BQR1K1 w - - 0 14",
            "4rrk1/pp1n3p/3q2pQ/2p1pb2/2PP4/2P3N1/P2B2PP/4RRK1 b - - 7 19",
            "r1bbk1nr/pp3p1p/2n5/1N4p1/2Np1B2/8/PPP2PPP/2KR1B1R w kq - 0 13",
            "3r2k1/1q3ppp/p3p3/1p6/3Qn3/1P2P3/P4PPP/2R3K1 b - - 0 28",
            "2r3k1/pp3ppp/4p3/3pP3/3P4/P4N2/1P3PPP/2R3K1 w - - 0 25",
            "8/5pk1/6p1/1p5p/1P1R3P/6P1/5PK1/3r4 w - - 0 45",
            "r1bqkbnr/pppp1ppp/2n5/4p3/4P3/5N2/PPPP1PPP/RNBQKB1R w KQkq - 2 3",
            "8/8/1p6/p1p1k3/P1P5/1P2K3/8/8 w - - 0 1",
            "8/8/4k3/3p4/3P4/4K3/8/8 w - - 0 50",
        };

        static void RunBench(int depth)
        {
            int[] board = new int[67];
            gameHistory.Clear();
            Array.Clear(tt, 0, tt.Length);
            Array.Clear(history, 0, history.Length);
            Array.Clear(counterMoves, 0, counterMoves.Length);
            Array.Clear(pawnCorr, 0, pawnCorr.Length);
            Array.Clear(capHist, 0, capHist.Length);

            long totalNodes = 0;
            var total = System.Diagnostics.Stopwatch.StartNew();
            for (int i = 0; i < BenchFens.Length; i++)
            {
                string[] fen = BenchFens[i].Split(' ', StringSplitOptions.RemoveEmptyEntries);
                if (!SetFen(board, fen, out bool white)) { Console.WriteLine($"bench: bad FEN {BenchFens[i]}"); continue; }
                gameHistory.Clear();
                ChooseMove(board, white, 86_400_000, 86_400_000, depth, 0, quietOutput: true);
                totalNodes += nodes;
                Console.WriteLine($"bench {i + 1,2}/{BenchFens.Length}: {nodes,10} nodes");
            }
            total.Stop();
            long ms = Math.Max(1, total.ElapsedMilliseconds);
            Console.WriteLine($"bench depth {depth} (net {nnuePath})");
            Console.WriteLine($"{totalNodes} nodes {totalNodes * 1000 / ms} nps ({ms} ms)");
        }

        static bool SetFen(int[] board, string[] f, out bool whiteToMove)
        {
            whiteToMove = true;
            if (f.Length < 2) return false;

            Array.Clear(board, 0, board.Length);

            int row = 0, col = 0;
            foreach (char c in f[0])
            {
                if (c == '/') { row++; col = 0; }
                else if (char.IsDigit(c)) col += c - '0';
                else
                {
                    int piece = pieceChars.IndexOf(c);
                    if (piece <= 0 || row > 7 || col > 7) return false;
                    board[row * 8 + col] = piece;
                    col++;
                }
            }

            whiteToMove = f[1] == "w";

            if (f.Length > 2)
            {
                foreach (char c in f[2])
                {
                    if (c == 'K') board[CR] |= 1;
                    if (c == 'Q') board[CR] |= 2;
                    if (c == 'k') board[CR] |= 4;
                    if (c == 'q') board[CR] |= 8;
                }
            }

            if (f.Length > 3 && f[3] != "-" && f[3].Length == 2)
                board[EP] = ParseSquare(f[3]);

            if (f.Length > 4 && int.TryParse(f[4], out int hmc))
                board[HMC] = hmc;

            return true;
        }

        static void Main(string[] args)
        {
            if (args.Length > 0 && args[0] == "perft")
            {
                PerftSuite();
                return;
            }

            if (args.Length >= 3 && args[0] == "datagen")
            {
                string outPath = args[1];
                int games = int.TryParse(args[2], out int g) && g > 0 ? g : 100;
                long nodesPerMove = args.Length >= 4 && long.TryParse(args[3], out long nl) && nl > 0 ? nl : 8000;
                if (args.Length >= 5)
                {
                    bool ok;
                    try { ok = nnue.LoadWeights(args[4]); }
                    catch (Exception) { ok = false; }
                    if (!ok)
                    {
                        Console.Error.WriteLine($"Datagen: could not load net '{args[4]}', aborting.");
                        Environment.Exit(1);
                    }
                    nnuePath = args[4];
                }
                else LoadDefaultNet();
                Console.WriteLine($"Datagen: using net {nnuePath}");
                RunDatagen(outPath, games, nodesPerMove);
                return;
            }

            if (args.Length > 0 && args[0] == "bench")
            {
                int depth = args.Length > 1 && int.TryParse(args[1], out int x) && x > 0 ? x : 10;
                if (args.Length > 2)
                {
                    bool ok;
                    try { ok = nnue.LoadWeights(args[2]); } catch (Exception) { ok = false; }
                    if (!ok) { Console.Error.WriteLine($"bench: could not load net '{args[2]}'"); Environment.Exit(1); }
                    nnuePath = args[2];
                }
                else LoadDefaultNet();
                RunBench(depth);
                return;
            }

            if (!Console.IsInputRedirected)
                Console.WriteLine("Suzu, a UCI chess engine. Load it in a chess GUI, or type 'uci' here ('quit' to exit).");
            UciLoop();
        }
    }
}
