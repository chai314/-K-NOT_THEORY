# A constant above pi for non-split nontrivial links

**Status: OPEN.** No proof. No counterexample either: among 359 tabulated tight knots and links up to 10 crossings none has R / alpha below 2 pi, but for non-alternating ones alpha <= Cr was used from memory.

## Why pi is the natural limit, and why it should break here
The unit circle has length / alpha = pi, so pi is the limit for all links. In a non-split nontrivial link every component is at least 4 pi long, so two points with arc separation u between pi and (length - pi) are at least 2 apart. Call this **(*)**. Hence no long piece of rope can stay near one unit circle.

## The plan that was followed
Moving average over a window l, heights pressed by lambda. Then alpha / L <= (mean window cost) + (near repair) + (far repair). The total must be below **1/pi = 0.3183**.
It needs three inputs. None is proved.

### Input 1: enough room between averaged strands, with lambda about 0.52
- A crossing with angle beta needs only lambda * gap >= 1 - beta/pi. Small gaps occur at large beta, where they are harmless.
- SEARCH, all pairs of points at least 2 apart: lambda = 0.511, 0.513, 0.517, 0.522, 0.533, 0.539 for l = 3.0, 3.4, 3.8, 4.2, 4.6, 5.2. (A value for 5.8 was below these, so that search had not converged.)
- SEARCH, matching points only: 0.531, 0.535, 0.552 for l = 3.0, 3.1, 3.4. So matching points nearly suffice.
- WRITTEN PROOF (short): match the points of the two windows, W_h = horizontal part of the difference minus its mean. If |W_h| < 2 on the window, then gap >= mean of sqrt(4 - |W_h|^2). Only horizontal differences cost anything.
- Missing: |W_h| < 2 (SEARCH: at most 1.97 at l = 3, but 2.07 at l = pi), and the worst case of the bound (SEARCH: lambda = 0.574 at l = 3). The worst case has a strand whose mean tangent is vertical; such strands rarely cross anything, so they could be paid for with bumps. With both projected mean tangents at least 0.2 or 0.4 long, lambda is 0.556 or 0.533 (SEARCH).
- The barycentre lemma alone gives 0.6325 at l = 3. That is too much: the coil below then costs 0.330.

### Input 2: the mean window cost is below 0.3183 with some room
- **Test every idea on this coil first:** helix of curvature 1, radius 0.862, rise 2.167 per turn. Nearest turns are 2.002 apart. Its cost:

| l | lambda | cost |
|---|---|---|
| 3.0 | 0.6325 | 0.3302 |
| 3.0 | 0.6006 | 0.3258 |
| 3.0 | 0.517 | 0.3157 |
| 3.4 | 0.513 | 0.2965 |
| 3.8 | 0.517 | 0.2725 |

- SEARCH, periodic ropes, l = 3.1, 3.4, 3.8: worst 0.2955, 0.2843, 0.2678.
- SEARCH, l = 3.4, lambda = 0.53, mean over stretches: length pi/2 worst 0.312, length pi worst 0.301. (An earlier value 0.2997 for pi/2 was wrong.)
- So the statement to prove is an average over stretches of length about pi. All attempts failed; see the table below.

### Input 3: near repair
- The estimate Phi in the 2.8 proof is far too large. SEARCH at l = 3: true value 0.00047 (Phi 0.0108) for lambda = 0.53, and 0.00010 (Phi 0.0060) for 0.575.
- At l = 3 and lambda = 0.53 the coil, repairs included, totals about 0.3179. The margin of 0.0004 is inside the search error. So **use l of at least 3.4**. For l > pi the lemmas of `proof_2_8.tex` need new proofs: that the averaged rope is embedded and has the same type.

## Attempts at Input 2
| Attempt | Result | Why it fails |
|---|---|---|
| Bound for a single window | 0.337 (l = 3.4) | a window may be a circle arc |
| Two windows at distance h | 0.3365 | a serpentine makes both nearly circular |
| Linear program with second moments and spectrum | 0.329 to 0.336 | allows a mixture of 88% circle and 12% straight, which no rope has |
| The same with one long window, chord >= 2 | 0.3168 at best (l = 6.6, lambda = 0.52) | below the limit, but no room for repairs |
| Gram matrices on a local piece, exact cost | about as good as real ropes | a certificate needs splitting in 9 or more numbers |
| Concave majorant, one middle window known | at least 0.3265 | neighbouring windows are not restricted enough |
| The same with two known windows | at least 0.3204 | same |

## Ideas not tried
1. **Curvature dichotomy.** alpha <= L/4 + 0.1197 (total curvature) already settles ropes with mean curvature below 0.57. Only strongly curved ropes are left. For those use (*) on pieces of length 2 pi to 3 pi directly: strong curvature with chord at least 2 forces torsion or a change of the side to which the rope bends, and both reduce |p''| of the averaged rope. Give this a quantitative form.
2. **Do not average by position but replace shapes.** A semicircle can be replaced by its diameter: a serpentine then gives 4.44, a coil replaced by its axis 3.9 (SKETCH, `experiments/rope_agent_B/HISTORY.md`). Missing: a rule for a general rope, and one common lambda for replaced and unreplaced parts.
3. **Better heights than lambda * z.** The least cost over all heights is a linear program on the diagram. On test curves it gives nearly exactly alpha (cost / L about 0.11 to 0.15). So the method has no limit at pi; only the universal choice of heights is weak. Find a better universal choice.
4. **Use a minimiser.** Shortest curves exist and satisfy a balance law (Cantarella, Fu, Kusner, Sullivan, *Ropelength criticality*). Can it exclude long pieces of curvature 1 without contact? We did not find a quotable statement.
5. **Special classes** that would already be new: links with a minimiser of mean curvature below 0.57; links in which every component is linked with two others, so that it is longer.
