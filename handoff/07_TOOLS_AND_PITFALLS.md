# Tools, tests, mistakes, references

## Scripts
Python 3 with numpy and scipy (used: 2.5.3 and 1.18.1); `verify_2_8.py` also needs mpmath. Run a script from its own folder. Set `OMP_NUM_THREADS=1` when you run several.

| Purpose | File |
|---|---|
| certified numbers of the 2.8 proof | `ropelength/notes/verify_2_8.py` |
| total constant for given l and lambda | `ropelength/notes/total_with_repair.py`, `repair/proved.py` |
| window cost of periodic ropes, search for bad ones | `ropelength/notes/abovepi.py`, `search_above_pi.py`, `search_above_pi_coils.py` |
| least gap, with crossing angle | `ropelength/notes/search_gap_angle.py` |
| linear program for the mean cost | `ropelength/notes/lp_average_cost.py` |
| true near and far repair | `experiments/rope_agent_A/run_near.py`, `run_far.py` |
| horizontal bound for matched points | `experiments/rope_agent_A/hor2.py`, `hor3.py`, `diagf.py` |
| local pieces, Gram matrices, majorants | `experiments/rope_agent_B/gr*.py`, `mj*.py` |
| lattice words, 29/9 | `arc_index/check_words.py`, `check_order.py`, `check_heights.py` |
| lattice searches and certificates | `experiments/lattice_heights` |

`handoff/experiments` is an archive of working scripts. They are not cleaned up. After the move we ran `tot`, `lplong`, `proved`, `verify`, `hx`, `final`, `turn5`, `hor2` and `ex` again and got the values in these notes.
Six of the C++ files were compiled. The rest was only copied, and a few scripts read files that another script writes.

Arguments of the less obvious ones (l = window length):
```
rope_agent_A/hor2.py  l seed beta seconds          (hor2.py 3.0 0 1 30 gives the gap 1.743)
rope_agent_A/hor3.py  l seed beta seconds floor    (floor = least length of the projected mean tangents)
rope_agent_A/diagf.py seed l seconds [points]
rope_agent_A/run_near.py l lambda seed seconds
rope_agent_A/run_far.py  l lambda [lambda ...]
rope_agent_B/ex.py    (best heights on test curves; lp.py is its library)
lattice_heights/turn5.py 5 4
```
Knot data: `experiments/inv.csv` (801 knots: length of the best known polygon, arc index, braid index, volume and more), `experiments/sc.csv` (249 polygons as words), `experiments/lattice_heights/tab.txt` (the same with arc index).

## Test curves: try to break your claim on these first
1. Circle of radius 1. Reaches pi exactly.
2. Straight line. Cost lambda/2.
3. **Coil**: curvature 1, radius 0.862, rise 2.167 per turn. It broke our first claim.
4. Serpentine: unit semicircles with alternating sides. It fools any test of two windows.
5. Fast zigzag: short arcs of curvature 1 with alternating turn. It kills smoothing of heights only.
6. Stadium: two semicircles with straight pieces.
7. Dense plain weave: arcs of radius 2 and 60 degrees, about 8.38 per crossing.
8. Hopf link of two circles of radius 2: length 8 pi, alpha 4.
9. Lattice: `dseendwssednwwsdennw`, the coil `s u u s w d n n d w`, `n n e e`, the staircase `e n`.

## Mistakes that cost us time
- **Random search misses structured examples.** Start searches also from the curves above. A smooth random start did not find the coil.
- **A search value is a lower estimate of a maximum.** The value 0.2997 became 0.312 with a better search. Report the number of starts and whether several starts agree.
- **Constraints that are only penalised** may be violated. Print the least distance with each result.
- **Hidden floors.** A lower limit on a denominator or on the length of a projected tangent hides the worst case.
- **An average is not a bound for each part.** Convex relaxations mix a circle with a line.
- **"By symmetry" or "similarly" hid the gap in 18/5.** Check the special places: ends of runs, corners next to vertical edges, common end points.
- **Quote the source, not a memory of it.** We first quoted a theorem of Cantarella, Kusner and Sullivan that covers linked components only; the Whitehead link needed another one from the same paper.
- **Factor 2.** Some papers divide length by the diameter of the rope, we divide by the radius.
- Keep runs near one minute, print partial results, and commit scripts early: scratch folders of cloud sessions are lost.

## References
| Source | Used for |
|---|---|
| Dynnikov, Prasolov, arXiv 1206.0898 | TB(K) + TB(mK) = -alpha(K) |
| Morton, Beltrami, Math. Proc. Camb. Phil. Soc. 123 (1998) 41-48, doi 10.1017/S0305004197002090 | alpha >= Cr + 2 for alternating links |
| Edwards, Kirby, Ann. of Math. 93 (1971) 63-88 | isotopy extension |
| Cantarella, Kusner, Sullivan, Invent. Math. 150 (2002), arXiv math/0103224 | component lengths, minimisers |
| Denne, Diao, Sullivan, arXiv math/0408026 | R >= 31.32 for nontrivial knots |
| Diao, arXiv 1901.10663 and 2208.00123 | earlier linear bounds: braid index, alternating knots |
| Ashton and others, arXiv 1002.1723 | table of tight knots and links |
| Klotz, arXiv 2611.14234 | newer general bound, slope for torus knots |
| Cromwell, Topology Appl. 64 (1995) 37-58 | arc index, alpha >= 2b |
| Cantarella, Fu, Kusner, Sullivan, *Ropelength criticality*, Geom. Topol. 18 (2014) | balance law; cited from memory, check before use |
