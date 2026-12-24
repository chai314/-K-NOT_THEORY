# Lean files for `ropelength/ropelength.tex`

Lean 4.25.0 with Mathlib v4.25.0. Build with `lake build`; it also prints the axioms (only `propext`, `Classical.choice`, `Quot.sound`).

**This is not yet a formal proof of the bound for alternating links.** `ropelength_alternating` has two assumptions, `hmean` and `hMB`, explained below.

## Proved
| Paper | Lean | Content |
|---|---|---|
| Lemma 3.1 | `arc_monotone`, `two_le_chord` | an arc of curvature at most 1 and length below pi runs upwards along its chord; at length pi the chord is at least 2 |
| Lemma 4.2, order of heights | `H_lt` | strands at pressed distance at least 1 keep their order |
| Lemma 4.3, signs | `sign_joint` | the signed number of half-twists is the absolute value |
| Lemma 4.4 | `mean_joint`, `le_sum_max` | the mean over c gives the sum of the maxima |
| Lemma 6.1 | `ropeConst_lt` | c < 1/2.7, by hand: c <= 1/pi + pi/64 + pi^3/16384 + 0.29 pi^5/131072 |
| end of Section 6 | `ropelength_ge`, `ropelength_alternating` | the last deduction, from the assumptions |

`ropeConst` is c after the substitution a = sin t.

## Assumed: published theorems
- `hMB`: arc index >= crossing number + 2 for non-split alternating links. H. R. Morton, E. Beltrami, *Arc index and the Kauffman polynomial*, Math. Proc. Cambridge Philos. Soc. 123 (1998), 41-48, with crossing number <= a-breadth of the Kauffman polynomial for alternating links: P. R. Cromwell, *Arc presentations of knots and links*, Banach Center Publ. 42 (1998), 57-64; M. B. Thistlethwaite, *On the Kauffman polynomial of an adequate link*, Invent. Math. 93 (1988), 285-296. Both as quoted in arXiv:1704.01787, Section 2.
- Used inside `hmean`: TB(K) + TB(mK) = -(arc index). I. Dynnikov, M. Prasolov, *Bypasses for rectangular diagrams*, arXiv:1206.0898, equation (2) and Corollary 3.

## Assumed: our own steps, not yet formalised
All of these are hidden in `hmean`, which says arc index <= c L.
- Lemmas 3.2 to 3.5: close points are on a short arc; the short arcs can be straightened without changing the link type.
- Lemma 4.1: approximation by a polygon.
- Lemmas 4.2 and 4.3: the lifted curves are Legendrian and have the right link type and framings.
- Section 5: the limit of small steps.
- Section 6: the mean over the sphere of directions equals the integral that defines c.
- Links, link types, crossing number, arc index and ropelength have no definitions here. They enter as numbers and as a set of lengths.
