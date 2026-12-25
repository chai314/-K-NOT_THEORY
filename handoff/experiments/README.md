# Archive of working scripts
Raw scripts, kept so that nobody has to write them again. See `../07_TOOLS_AND_PITFALLS.md` for the useful ones.

| Folder | Content |
|---|---|
| `lattice_heights` | heights on lattice polygons, turning per word (`turn*.py`), certificates for all words (`allwords_*.cpp`), searches for short polygons (`ann.cpp`, `minX.cpp`, `coil.cpp`, `per.cpp`). C++: `g++ -O2 -std=c++17 file.cpp` |
| `lattice_halving` | joining every second vertex: 19/6, 29/9 and the attempts beyond |
| `rope_agent_A` | gap lemma, matched points, repair cost. `RESULT.md` is the agent's own log |
| `rope_agent_B` | relaxed rule, linear program, 2.8 proof, mean window cost. `HISTORY.md` is the agent's own log |
| `rope_main` | first versions of the scripts in `ropelength/notes`, and `tot.py`, `lp2.py`, `gapang2.py`, `diag2.py` |

The two logs contain early claims that were corrected later. Where they disagree with the files in `handoff/`, use the files in `handoff/`.
