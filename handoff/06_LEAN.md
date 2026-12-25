# Lean

`lean/ropelength`: Lean 4.25.0 with Mathlib v4.25.0. Main theorem `ropelength_ge_of_alternating` in `Ropelength/Smooth.lean`:
for every non-split alternating link type L, R(L) >= 2.7 (Cr(L) + 2). No `sorry`; axioms only `propext`, `Classical.choice`, `Quot.sound`.

It has three hypotheses, each a published theorem, compared with its source by an AI:
| Name | Source |
|---|---|
| `IsotopyExtensionThm` | Edwards-Kirby 1971, Corollary 1.4 |
| `DynnikovPrasolovThm` | Dynnikov-Prasolov, arXiv 1206.0898, Corollary 3 with equation (2); joining the two is a short argument outside Lean |
| `MortonBeltrami` | Morton-Beltrami 1998, Corollary 6 |

`lean/ropelength/README.md` explains every file. `PLAN.md` is the old plan, kept as a record.
Other developments: `lean/len52` (no Mathlib) and `lean/tophyp` belong to the paper on the knot 5_2.

## Set-up
- `cd lean/ropelength && lake exe cache get && lake build`. If the host of the cache is blocked, Mathlib must be built from source, which takes hours.
- If `lean/tophyp/.lake/packages` exists, link it as `lean/ropelength/.lake/packages`, so that Mathlib is stored once.
- After every change: `lake build`, then `python3 scripts/check_forbidden.py` from the root.
- To check one file fast, build only its module: `lake build Ropelength.Mean`.

## What helped
- **Choose the route for Lean, not the route of the paper.** Keep the smooth projection and change only the heights. No polygons, no limit, no error term.
- Replace "generic" by "for almost every direction", and get it from Sard-type results in Mathlib.
- Define the linking number by the Gauss integral, and prove invariance with Stokes on a rectangle.
- To compare two framings, move all turns into one short vertical piece; there the difference is a small circle.
- State outside theorems as a `def ... : Prop` and take them as hypotheses. Never use `axiom`. Test them on examples: two early definitions made a hypothesis false.
- Ropes of thickness 1 are only C^(1,1). Prove the theorem for smooth links, then approximate (`Smooth.lean`).

## Order for formalising 2.8 (problem F1)
1. Barycentre lemma and the variance bound l^2/12. Short.
2. The averaged curve: regular, C^2, bounds for p' and p''; pairs of points (Lemma "gap"); monotone short arcs.
3. Isotopy from the rope to its average: a `RegularFamily`, then the existing `isotopyExtension_of_thm`.
4. The relaxed rule. `Window.lean` has the case of a full unit; the new order lemma is one line with fractional parts.
5. Bumps: extra vertical pieces in the lift. `Cells.lean` allows any finite division.
6. The mean over directions of a sum over double pairs. This needs the area formula for a map from pairs of parameters to the sphere. **Probably the hardest step.** An inequality is enough.
7. The four numbers. Use rational bounds and series, as in `Constant.lean`. The margin 0.000006 makes this unpleasant; aim for 2.75 or 2.79 first.
