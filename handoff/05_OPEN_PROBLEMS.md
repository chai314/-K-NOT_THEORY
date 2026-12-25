# Open problems, ready to start

Claim a problem in [CLAIMS.md](CLAIMS.md) first. The order inside each part is our estimate of value for the effort.
Every problem has a first step and a test for "done".

## Part R: ropelength
**R0. Check the proof of 2.8.** *(best first task; needs no new idea)*
Read `ropelength/notes/proof_2_8.tex` line by line as a hostile referee, and write your own program for the four numbers.
First step: (G3) and Lemma "triple points", then the width and disc lemmas, then the limit of polygons with bumps.
Done: a report with every gap or "none", and an independent value below 0.357143. If the margin worries you, redo it for 2.79.

**R2. The gap lemma for matched points.** *(bottleneck for 2.85 or more, and for the goal above pi)*
Two curves of curvature at most 1 and length l (3 to 3.8), matched points at least 2 apart, projected mean tangents parallel. Prove gap >= 1/lambda with lambda at most 0.575, better 0.53.
First step: treat only pairs whose projected mean tangents are at least 0.3 long. Prove |W_h| < 2 there, using that the horizontal difference has mean zero and curvature at most 2. Pay for the other pairs with bumps.
Test: your bound must respect the SEARCH values in [03](03_ABOVE_PI.md). `experiments/rope_agent_A/hor3.py`, `diagf.py`.
Done: a written lemma, and the new total from `ropelength/notes/total_with_repair.py`.

**R3. Near repair.** *(together with R2 gives about 2.85 to 2.88 for all links)*
The estimate Phi takes the least distance, the worst angle and no steepness at the same time. The true value is 23 to 60 times smaller.
First step: for separation at least pi, sliding both points together keeps the matched distance at least 2; so R2 applies when the projected tangents point the same way. For separation below pi, the least distance is attained by a plane arc, where the determinant is 0; find an inequality that uses both.
Done: a proved bound of at most Phi/2 for l = 2.8 to 3.0 and lambda near 0.575.

**R4. Mean window cost.** *(the hardest input for a constant above pi)*
Prove for l in [3.4, 3.8], lambda near 0.53: the mean cost over every stretch of length about pi is at most 0.305, for all curves with curvature at most 1 and property (*).
First step: test your inequality on the coil, the serpentine of semicircles, the circle followed by a straight line, and the dense weave. Then see the list of failed attempts in [03](03_ABOVE_PI.md).
Lead: a near-circular window forces, within the next length of about pi, a stretch where |p''|/|p'| is smaller by a fixed amount.
Done: a proof, or a rope that violates it.

**R5. Windows longer than pi.** Prove that the averaged rope is embedded and has the same type for l in (pi, 3.8], given (*). Needed for R4 to be useful. First step: Lemmas "reg", "gap" and "mono" of `proof_2_8.tex`; find where l <= pi is used.

**R6. Is 2 pi right?** Look for a non-split link with R/alpha below 2 pi. Dense alternating weaves are the riskiest family; one weave has length about 8.38 per crossing, and 2 pi per crossing would be the critical value. Done: a family with a computed ratio below 2 pi, or a table that shows how close weaves come.

**R7. Special classes above pi.** For example links with a shortest curve of mean curvature below 0.57, or sums of Hopf links, where length >= 4 pi per component is enough. Smaller results, but complete ones are within reach.

**R8. Better universal heights.** The linear program for the best heights gives nearly alpha on test curves (`experiments/rope_agent_B/ex.py` with `lp.py`). Look at its solutions for a coil, a torus knot and a weave, and find a formula that beats lambda z. This could replace R2 to R4.

## Part L: lattice
**L1. Check the proof of 29/9** in `arc_index/arc_index_bound.tex` as a hostile referee. First step: Section 8 and the repair count. Done: a report, and an independent version of `check_words.py`.

**L2. Pass 10/3.** Mixing the axis bound and the halved bound cannot pass 10/3, because of `dseendwssednwwsdennw`. Find any choice of heights that costs less than 0.3 L on this word. If this works, build a third bound to mix in.

**L3. Close the gap in 18/5.** Control the half-edges next to vertical runs (working notes, Section 14). A repair would give 3.6, more than 29/9.

**L4. Payments for pairs of strands.** Find a rule that covers all conflicts and costs less than 1/3 per edge. Statement S shows that directions with a small price exist under a weaker rule. See Sections 11 to 13.

**L5. The constant.** Prove 6 alpha + c <= L + C for some c > 0, or find a knot polygon with 6 alpha + 6 > L + C.

## Part F: Lean
**F1. Formalise 2.8.** Reuse the isotopy and framing part of `lean/ropelength`, which does not depend on the constant. New: moving average, barycentre lemma, relaxed rule, bumps, mean over pairs of points, four numbers. See [06](06_LEAN.md) for an order.
**F2. Rectangular diagrams.** Define them, so that the last deduction from Dynnikov-Prasolov is inside Lean.
**F3. Examples.** Show that the definitions behave: arc index of the unknot 2, of the Hopf link 4.

## Part P: people and paper
**P1.** A knot theorist should read `lean/ropelength/Ropelength/Defs.lean` and the three hypotheses.
**P2.** The paper states 2.7. Whether 2.8 goes in is the decision of the owner. The suggestion on the table: keep 2.7 as the main proof, add 2.8 as a separate section, and say that Lean covers 2.7 only.
**P3.** Add the comparison with other bounds, and cite arXiv 2611.14234.

## A prompt for a new agent
> Work in the repository on a new branch started from `research/handoff`. Read `handoff/README.md`, `handoff/04_DEAD_ENDS.md` and the section of problem **<ID>** in `handoff/05_OPEN_PROBLEMS.md`, then the files it names. Claim the problem in `handoff/CLAIMS.md`. Before you try to prove an inequality, try to break it with the test curves in `handoff/07_TOOLS_AND_PITFALLS.md`. Say for every statement whether it is proved, computed or only searched. Record failures in `04_DEAD_ENDS.md`.
