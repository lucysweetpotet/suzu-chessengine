# Suzu (鈴)

uci chess engine in c#(and some rust cause of bullet), single threaded, nnue eval trained with [bullet](https://github.com/jw1912/bullet)

started as a random idea when i was bored once, well... kind of got obsessed so here we are. i havent bothered uploading it to git before(also didnt feel necessary cause like... what for) but suzu is pretty strong now so i figured i might as well

## features

- net: (768 → 768)×2 -> 8 screlu, ~2B selfplay positions. avx2/neon, lazy accumulator updates and pawn correction history
- board: bitboards with magic movegen
- search: pvs, aspiration windows, tt, qsearch with see, params tuned with spsa
- pruning: rfp, null move, futility, lmp, see pruning, lmr, iir, check + singular extensions
- move ordering: tt move, mvv-lva, killers, countermoves, history
- time management: also looks at how many nodes went into the best move, movestogo works
- uci stuff: stop, go infinite, ponder, multipv, searchmoves

## building

needs the [.net 11 sdk](https://dotnet.microsoft.com/download)

```bash
git clone https://github.com/lucysweetpotet/suzu-chessengine.git
cd Suzu
dotnet publish -c Release -o ./publish
```

the net (`suzu_r11_ob768_12x.bin`) gets built into the exe, so it has to be in the folder when you build

## usage

load it into a uci gui (cute chess, en croissant, arena, etc.) or run it and use it in the terminal

| option | default | what it does |
| :--- | :--- | :--- |
| `Hash` | `256` | tt size in mb (1 – 32768) |
| `Move Overhead` | `50` | ms kept back each move for gui lag (0 – 5000) |
| `MultiPV` | `1` | number of lines in analysis |
| `EvalFile` | `<embedded>` | load a different net, falls back to the embedded one if it fails |
| `Threads` | `1` | only 1, its just there for guis that want it |
| `Ponder` | `false` | yea.. ponder |
| `Clear Hash` | | take a wild guess |

other commands:

```bash
suzu bench [depth] [net_file]     # 18 positions, depth 10 by default
suzu perft                        # movegen self test
suzu datagen <out.plain> <num_games> [nodes_per_move] [net_file]   # self-play data for bullet
```

## thanks

[bullet](https://github.com/jw1912/bullet) for nnue training, [fastchess](https://github.com/Disservin/fastchess) for testing, [chess programming wiki](https://www.chessprogramming.org/) for reference, and my grandpa the goat who first taught me how to play chess 

## license

gpl v3, code and nets. see [LICENSE](LICENSE)

### disclaimer
engine code create with the assistance from claude
