# What did not work, and why

Please add your own failures here. A good entry says **what exactly was shown to fail** and **what is still possible**.
"Dead" refers to the idea in the form described. A changed form may work.

## Ropelength
| Idea | Verdict | Reason | What is left |
|---|---|---|---|
| Heights lambda z + psi(tangent direction) | DEAD (WRITTEN PROOF) | the mean over v is convex in psi, and averaging over rotations gives psi = 0 | nothing in this form |
| Smooth only the heights, keep the projection | DEAD (WRITTEN PROOF) | a fast zigzag with curvature 1 keeps its full turning cost | smooth the whole curve; this gave 2.8 |
| Longer straight steps instead of a moving average | not finished | gains only at second order; the height loss looks of the same order | low priority |
| Choose the best direction v instead of the mean | DEAD | many circles in all directions cost the same from every v | could help for a special small link |
| Other projections (cones, open books) | DEAD | they bound the braid index, and alpha >= 2b goes the wrong way | |
| Counting regions or crossings of a view | DEAD | the number of crossings in a view can be of order L^(4/3) | |
| Cutting and gluing the rope | not pursued | no control of alpha under surgery | |
| Moving the rope inside its tube | no universal gain | helps coils of radius below 0.38; circles neutral; serpentines get worse | mix with other methods |
| Kernels other than the uniform window | no gain among symmetric unimodal ones | the uniform window is best there | others lose the bound for p'' |
| A larger vertical gap for steep strands | false for arcs of length exactly pi | a planar arc has gap 2.544, less than 2 sqrt 2 | true for longer arcs |
| Window l = 3 for the goal above pi | too tight | the coil, cost 0.3258 with lambda = 0.6006 and 0.3157 with 0.517 | l >= 3.4 with lambda near 0.52 |
| Mean window cost by second moments | DEAD | mixtures of circle and straight windows | needs information that is not an average |
| Mean window cost by case splitting | too large | 9 or more numbers; the versions with 2 and 4 numbers fail | an inequality between neighbouring windows |
| Halving the near repair as the only change | little gain | even with near repair 0 and the barycentre gap the constant is only about 2.83 | needs the better gap too |

## Lattice length
| Idea | Verdict | Reason | What is left |
|---|---|---|---|
| Better heights only, for any polygon | cannot give 4 (heuristic) | three interleaved families of stacked staircases | use that the polygon is shortest |
| Shortest polygons have at most L/2 corners | open, maybe false | not reached for 9_1, 10_125, 10_71, 10_77 | |
| Slopes 18/5 and 300/83 | **GAP** | half-edges next to vertical runs | Section 14 of the working notes |
| One direction per vertex | stops at 15/4 | turning 0.30 per edge | one direction per staircase |
| Payment by single strands | no rule below 1/3 found | correct rules cost 0.3875 or more per edge in our tests | charge pairs of strands |
| Halving with other squeezes (mu from 1/2 to 1) or other payments | no gain | a linear program returns 29/9 | heights by type of step; leave some corners uncut |
| The +6 in 6 alpha + 6 <= L + C, axis by axis | DEAD | `enuenwdnwsdwseus` has equality on one axis | use all axes together |
| Other invariants: volume, determinant, braid index | true but weak | constants far from the data (volume: 305 against about 3.4) | improve the constant 305 |

## Lean
| Idea | Verdict |
|---|---|
| Follow the paper's polygons (Lemmas 4.1 to 4.4) | avoided; smooth lifts over a fixed projection are much easier and need no error term |
| Assume "change of framing" and "linking number is invariant" | not needed; both are now proved with the Gauss integral |
| Assume isotopy statements in our own wording | rejected by the owner; now derived from Edwards-Kirby, Corollary 1.4 |
| Rectangular diagrams | not defined; so one short deduction from Dynnikov-Prasolov is outside Lean |
