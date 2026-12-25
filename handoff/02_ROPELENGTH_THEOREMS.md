# Ropelength: what is proved, and how

R = length / radius. A curve of thickness 1 has curvature at most 1, and points whose arcs between them are both at least pi long are at least 2 apart.

## The proof of 2.7 (paper, and Lean by a slightly different route)
1. Fix a direction v of view. z = height, theta = direction of the projection in half-turns.
2. Two strands that cross in the view are at least 2 apart in height, except the ends of short monotone arcs. These arcs are made vertical first ("straightening").
3. So heights can be pressed by 1/2 and still be moved into windows of length 1 without changing the order. This gives, for almost every v,
   alpha(K) <= integral of max(|z'|/2, |theta'|) ds.
4. The mean over v is at most c0 L with c0 = 0.36969, and 1/c0 = 2.705. The worst curve is a circle of radius 1.
5. For non-split alternating links alpha >= Cr + 2 (Morton-Beltrami, Corollary 6).

## The proof of 2.8 (`ropelength/notes/proof_2_8.tex`, check with `verify_2_8.py`)
Three new ideas:
- **Relaxed crossing rule.** With delta = fractional part of (theta_over - theta_under), the pressed height difference must be at least delta in one structure and 1 - delta in the other, not 1 in both. Tested on more than 200000 random cases.
- **Barycentre lemma.** |E a - E b|^2 = E|a-b|^2 - Var a - Var b. So if the rope is replaced by its moving average over a window of length l, two far strands keep a distance of at least sqrt(4 - l^2/6). The averaged rope is shorter and turns less.
- **Bumps.** Press a little too much, and repair the few crossings that go wrong by lifting the upper strand locally. The mean cost of all repairs is an integral over pairs of points: (1/4 pi) times the integral of |det(p1', p2', u)| / rho^2 times the missing height.

Numbers for l = 2.8, heights pressed by 1/sqrt(4 - l^2/6): window cost at most 0.355610, repairs at most 0.001527, total 0.357137 < 5/14 = 0.357143. **The margin is very small**; a safer statement is 2.79.
Read hardest: the lemma that no three points lie on one line of view, the width and disc lemmas, and the limit of polygons with bumps. Two AI readers found no error.

Best total with a written argument: 2.8078 (l = 2.9, smaller pressing, far bumps paid with a bound for the length of rope near a point; `ropelength/notes/repair/`). Floating point, unchecked lemmas, and too small a gain to use.

## Other statements
| Statement | Status |
|---|---|
| No constant above pi holds for **all** links (unit circle: length 2 pi, alpha = 2) | WRITTEN PROOF |
| alpha <= L/4 + 0.1197 (total curvature). So mean curvature below 0.5707 gives L >= pi alpha, and curvature at most 1/2 gives L >= 3.62 alpha | WRITTEN PROOF, constants by quadrature |
| Every component of a non-split nontrivial link has length >= 4 pi | from Cantarella-Kusner-Sullivan: Theorem 21 with Proposition 20 (this covers the Whitehead link); knots: Theorem 19 |
| R >= 3.48 alpha for nontrivial knots with alpha <= 9 | from R >= 31.32 (Denne-Diao-Sullivan) |
| R(Hopf link) = 8 pi and alpha = 4, so R/alpha = 2 pi | published |
| R >= 5.4 b(K) | WRITTEN PROOF, from alpha >= 2b |

## How strong is it?
For alternating knots, 2.7 (Cr+2) is better than the general bounds we found from 11 crossings on.
| Cr | 2.7 (Cr+2) | best earlier general bound |
|---|---|---|
| 3 | 13.5 | 31.5 |
| 10 | 32.4 | 32.7 |
| 11 | 35.1 | 33.7 |
| 100 | 275 | 80 |
| 1000 | 2705 | 373 |

Diao's linear bound for alternating knots has slope 1/56. The true slope for (2,p) torus knots is at most 7.31 (quoted in arXiv 2611.14234).
