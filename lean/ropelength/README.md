# Lean files for `ropelength/ropelength.tex`

Lean 4.25.0 with Mathlib v4.25.0. Build with `lake build`; it also prints the axioms (only `propext`, `Classical.choice`, `Quot.sound`).

**This is not yet a formal proof of the bound for alternating links.** `ropelength_alternating` has two assumptions, `hmean` and `hMB`, explained below.

## The statement
`link_lemma` in `Defs.lean`: for every C^2 link of thickness at least 1 that is alternating and not split, length >= 2.7 (crossing number + 2).
Link types, arc index, crossing number, alternating and split are defined there. **The definitions have not been reviewed**; read them before trusting the statement. A first draft of the arc index was wrong (it allowed a segment of the axis, giving the unknot index 1 and so making `MortonBeltrami` false and the theorem empty). `not_isArcPresentation_one` now rules that out, A second flaw of the same kind: the empty link (no components) also made `MortonBeltrami` false; it now asks for at least one component. `Examples.lean` now proves that the round circle of radius 1 is a thick link, has arc index 2 and crossing number 0, is alternating and not split, and satisfies the conclusion. No knotted or multi-component example has been checked, so crossing number and alternating are only tested in the trivial case.
It has two hypotheses:
- `MortonBeltrami`: published (references below).
- `TopologicalStep`: **our own, not proved.** For every C^2 thick link, `TwistBound` holds at its arc index.

Nothing is declared as an `axiom`.

## Proved
| Paper | Lean | Content |
|---|---|---|
| Lemma 3.1 | `arc_monotone`, `two_le_chord` | an arc of curvature at most 1 and length below pi runs upwards along its chord; at length pi the chord is at least 2 |
| Lemmas 3.1 to 3.3 for links | `ThickLink`, `arc_up`, `near`, `width` | points at distance less than 2 are joined by an arc shorter than pi; such an arc stays within distance 1 of its vertical chord; every component has length at least 2 pi |
| Lemma 3.4 | `disc_inter_link`, `disc_inter_disc` | the discs used for straightening meet the link only in their own arcs, and each other at most in end points |
| Lemma 4.2, order of heights | `H_lt` | strands at pressed distance at least 1 keep their order |
| Choice of the short arcs (Section 3) | `exists_listing`, `exists_choice`, `ae_generic` | for almost every direction of a C^2 link there are finitely many short arcs, and a suitable family of them can be chosen |
| Lemma 3.5, distances | `free_free`, `free_chord`, `chord_chord` | the facts about the points that are not replaced and about the vertical chords |
| Section 5, turning | `turning`, `abs_arg_le`, `max_abs_integral_le` | change of direction of a plane curve |
| Section 6, mean over directions | `mean_viewCost`, `mean_cost` | the mean of the cost over all directions is at most c |
| Theorem 1.2 from Theorem 1.3 | `le_const_mul_length`, `alternating_le_length` | for C^2 thick links: the inequality for one direction (`ViewInequality`) gives the bound on the length |
| Theorem 1.3 from the topology | `viewInequality_of_twistBound`, `alternating_le_length_of_twistBound` | all the analysis of Theorem 1.3; the one assumption left from our paper is `TwistBound` |
| Lemma 4.2, parts of `TwistBound` | `window_legendrian`, `lift_legendrian`, `lift_order` | the lifted pieces satisfy the contact condition and keep the order at crossings (plane facts; no curve in space is built yet) |
| Lemma 4.3, signs | `sign_joint` | the signed number of half-twists is the absolute value |
| Lemma 4.4 | `mean_joint`, `le_sum_max` | the mean over c gives the sum of the maxima |
| Lemma 6.1 | `ropeConst_lt` | c < 1/2.7, by hand: c <= 1/pi + pi/64 + pi^3/16384 + 0.29 pi^5/131072 |
| end of Section 6 | `ropelength_ge`, `ropelength_alternating` | the last deduction, from the assumptions |

`ropeConst` is c after the substitution a = sin t.

## Assumed: published theorems
- `hMB`: arc index >= crossing number + 2 for non-split alternating links. H. R. Morton, E. Beltrami, *Arc index and the Kauffman polynomial*, Math. Proc. Cambridge Philos. Soc. 123 (1998), 41-48, with crossing number <= a-breadth of the Kauffman polynomial for alternating links: P. R. Cromwell, *Arc presentations of knots and links*, Banach Center Publ. 42 (1998), 57-64; M. B. Thistlethwaite, *Kauffman's polynomial and alternating links*, Topology 27 (1988), 311-318. Both as quoted in arXiv:1704.01787, Section 2.
- Used inside `hmean`: TB(K) + TB(mK) = -(arc index). I. Dynnikov, M. Prasolov, *Bypasses for rectangular diagrams*, arXiv:1206.0898, equation (2) and Corollary 3.

## Assumed: our own steps, not yet formalised
All of these are hidden in `hmean`, which says arc index <= c L.
- Lemma 3.5, the isotopy: the short arcs can be straightened without changing the link type.
- Lemma 4.1: approximation by a polygon.
- Lemmas 4.2 and 4.3: the lifted curves are Legendrian and have the right link type and framings.
- Section 5: the limit of small steps.
- So the one assumption of our own, in `alternating_le_length_of_twistBound`, is `TwistBound`: for almost every direction there is a division of the link whose half-twist count (`twists`) is at least twice the arc index, for every window shift. This is Sections 3 and 4 of the paper: straightening, the lifts, Dynnikov-Prasolov and the framing count. It also asks that the link is C^2, a smaller class than in the paper.

**Caution.** `TwistBound` is phrased for the smooth lifts of PLAN.md section 3 (values taken at division points of the curve itself), not for the polygon of the paper (Lemmas 4.1 to 4.4). The paper and its referee do not cover that version. PLAN.md section 3a gives the argument for it, which only its author has checked.
- Link types, crossing number and arc index have no definitions here. They enter as numbers and as a set of lengths. `ThickLink` defines links of thickness at least 1, but it is not yet connected with `Main.lean`.

`PLAN.md` has the plan for the remaining work.
