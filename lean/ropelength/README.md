# Lean files for `ropelength/ropelength.tex`

Lean 4.25.0 with Mathlib v4.25.0. Build with `lake build`; it also prints the axioms (only `propext`, `Classical.choice`, `Quot.sound`).

## The theorem
`ropelength_ge_of_alternating` in `Smooth.lean`: for every non-split alternating link type L, R(L) >= 2.7 (Cr(L) + 2).
`ropelength_alternating_thick` is the same statement for one link of thickness at least 1. The links are those of the paper: the unit tangent need not be differentiable.
`ropelength_alternating_link` in `Final.lean` is the case of C^2 links, from which the general case follows by smoothing.

**No step of our own paper is assumed.** The theorem has five hypotheses, all published theorems, stated as `Prop` and listed below. Nothing is declared as an `axiom`.

**Limits**
- `ThickLink` asks for (T1) and, in place of (T2), that a chord normal to the link at both ends has length at least 2. `normal_of_discs` proves that (T2) gives this, so no link of the paper is left out.
- The five hypotheses are our wording of the published theorems. If one were stated wrongly, the theorem could be empty. No human expert has compared them with the sources. An AI reviewer looked for counterexamples and found none: the signs of `FramingChange` and `DynnikovPrasolov` were tested numerically (circle, a non-planar curve, a square, one unknot with a cusp; the bound is sharp for the unknot), the other three were checked by reasoning only. The Hopf link, knotted examples and rests were not tested numerically.
- The definitions (link type, arc index, crossing number, alternating, split) are in `Defs.lean` and have not been reviewed by a human expert. Two early drafts had errors that made a hypothesis false; `not_isArcPresentation_one` and the condition `0 < L.n` fixed them. `Examples.lean` checks the round circle only.
- The Lean proof uses smooth lifts, not the polygon of the paper (Lemmas 4.1 to 4.4). It is a different proof of Theorem 1.3.

## The published hypotheses
| Lean | Content | Reference |
|---|---|---|
| `IsotopyExtension` | a locally flat isotopy of a link extends to an ambient isotopy | R. D. Edwards, R. C. Kirby, *Deformations of spaces of imbeddings*, Ann. of Math. 93 (1971), 63-88 (corollary number not checked) |
| `LinkingInvariance` | the Gauss integral of two disjoint closed curves does not change under a homotopy that keeps them disjoint | D. Rolfsen, *Knots and Links*, Chapter 5 |
| `FramingChange` | a full right-handed turn of a framing adds 1 to the linking number with the push-off | Rolfsen, as above; H. Geiges, *An Introduction to Contact Topology*, Chapter 3 |
| `DynnikovPrasolov` | TB(K) + TB(mK) = -(arc index), used as an inequality for Legendrian representatives | I. Dynnikov, M. Prasolov, *Bypasses for rectangular diagrams*, arXiv:1206.0898, equation (2) and Corollary 3 |
| `MortonBeltrami` | arc index >= crossing number + 2 for non-split alternating links | H. R. Morton, E. Beltrami, Math. Proc. Cambridge Philos. Soc. 123 (1998), 41-48; P. R. Cromwell, Banach Center Publ. 42 (1998), 57-64; M. B. Thistlethwaite, Topology 27 (1988), 311-318. Known to us only as quoted in arXiv:1704.01787, Section 2 |

Remarks on the wording:
- Curves may rest (constant parametrisation on intervals), and are piecewise C^1. The sources state the theorems for smooth or topological curves without rests. The passage is standard but is ours.
- The contact structures are ker(sin(pi z) dx - cos(pi z) dy) and its mirror image. They are the standard ones up to a change of coordinates. `s = 1` is the negative one.
- Books by Rolfsen and Geiges, and Edwards-Kirby, are cited from memory. Check the places before publication.
- The sign in `FramingChange` was tested numerically on a circle with 0, 1, 2 and -1 turns.

## How the topological step is proved
| File | Content |
|---|---|
| `Published.lean` | the first four hypotheses, and coordinates |
| `Cells.lean` | curves made of unit cells; the family from the straightened link to a lift is regular |
| `Framing.lean`, `Turns.lean` | push-offs, Legendrian lifts, and `arcIndex_le`: the arc index is at most half the number of half-twists of the two lifts |
| `Zig.lean`, `Track.lean`, `Assemble.lean` | the cells of a component that is cut at division points |
| `Triple.lean` | for almost every direction no three points of the link lie on one line of sight |
| `Concrete.lean` | this data for a thick link |
| `Straighten.lean` | the straightening of the short arcs is a regular family |
| `Final.lean` | `topological_step` and the theorem for C^2 links |
| `LinkEquiv.lean` | isotopy is an equivalence relation; crossing number, alternating and split respect it |
| `Robust.lean` | curves C^1-close to a thick link are embedded, have its link type, and have no short normal chord |
| `Smooth.lean` | every thick link is a limit of C^2 thick links of the same type; the final theorems |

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
| Theorem 1.3 from the topology | `viewInequality_of_twistBound`, `alternating_le_length_of_twistBound` | all the analysis of Theorem 1.3, from `TwistBound`, which `topological_step` proves |
| Lemma 4.2, parts of `TwistBound` | `window_legendrian`, `lift_legendrian`, `lift_order` | the lifted pieces satisfy the contact condition and keep the order at crossings |
| Lemma 4.3, signs | `sign_joint` | the signed number of half-twists is the absolute value |
| Lemma 4.4 | `mean_joint`, `le_sum_max` | the mean over c gives the sum of the maxima |
| Lemma 6.1 | `ropeConst_lt` | c < 1/2.7, by hand: c <= 1/pi + pi/64 + pi^3/16384 + 0.29 pi^5/131072 |
| end of Section 6 | `ropelength_ge`, `ropelength_alternating` | the last deduction, from the assumptions |

`ropeConst` is c after the substitution a = sin t.

`Main.lean` keeps an older form of the last deduction, with the assumptions `hmean` and `hMB`. It is superseded by `Final.lean`.
