# Handoff: lower bounds for lattice length and ropelength

Written 2026-12-25 for agents and people who continue this work and start without any context.
Everything on this branch (`research/handoff`) was started from `claude/focused-fermi-9ecopy` at commit 5fa41b12.

## The question
Let alpha(K) be the arc index and Cr(K) the crossing number.
- **Len(K)**: least number of edges of a polygon of type K in the cubic lattice.
- **R(K)**: ropelength, length divided by the *radius* of the rope. (Some papers divide by the diameter; then all constants are halved.)

How large must Len and R be in terms of alpha? Conjectures of this project:
1. Len(K) >= 4 alpha(K) + 4 for nontrivial knots, with equality only for the trefoil.
2. R(K) >= 2 pi alpha(K) for non-split nontrivial links, with equality for the Hopf link. (Weaker first goal: any constant above pi.)

## Where things stand
| Statement | Status | Where |
|---|---|---|
| R(K) >= 2.7 (Cr(K)+2), non-split alternating links | **LEAN**, from three published theorems | `lean/ropelength`, `ropelength/ropelength.tex` |
| R(K) >= 2.7 alpha(K), all links | WRITTEN PROOF | `ropelength/ropelength.tex` |
| R(K) >= 2.8 alpha(K), all links | WRITTEN PROOF, numbers by interval arithmetic, not in the paper | `ropelength/notes/proof_2_8.tex` |
| Any constant above pi, non-split nontrivial links | **OPEN**, no counterexample known | [03](03_ABOVE_PI.md) |
| Len(K) >= 29/9 alpha(K), nontrivial knots | WRITTEN PROOF with a finite integer computation | `arc_index/arc_index_bound.tex` |
| 6 alpha(K) <= L + C (C = number of corners) | WRITTEN PROOF | same |
| Len(K) >= 4 alpha(K) + 4 | **OPEN**, true for all 801 knots in our table | [01](01_LATTICE_LENGTH.md) |
| Len(K) > Vol(K)/305, hyperbolic knots | WRITTEN PROOF | `length_volume/length_volume.tex` |

**No human expert has reviewed any of this.** "WRITTEN PROOF" means: a complete argument, read by AI only.

## Labels used in all files
- **LEAN**: checked by Lean.
- **WRITTEN PROOF**: complete argument, read by AI only.
- **SKETCH**: the argument is there, but steps are not written out or not checked.
- **COMPUTED**: a finite or numerical computation that covers all cases of what it claims, up to rounding.
- **SEARCH**: the worst case that a local search found. A worse case may exist; more than once one was found later.
- **DEAD**: refuted, or shown to be unable to reach the goal. The reason is given.
- **GAP**: was believed proved; an error was found.

## Read in this order
1. This file.
2. [05_OPEN_PROBLEMS.md](05_OPEN_PROBLEMS.md): tasks that can be started now, each with a first step and a test for "done". Claim one in [CLAIMS.md](CLAIMS.md).
3. The file for your topic: [01 lattice length](01_LATTICE_LENGTH.md), [02 ropelength theorems](02_ROPELENGTH_THEOREMS.md), [03 above pi](03_ABOVE_PI.md), [06 Lean](06_LEAN.md).
4. [04_DEAD_ENDS.md](04_DEAD_ENDS.md) **before you try a new idea**. It lists what failed and why.
5. [07_TOOLS_AND_PITFALLS.md](07_TOOLS_AND_PITFALLS.md): scripts, set-up, references, and mistakes that cost us time.

## Rules set by the owner of the repository
- Results from other papers may be used, with a proper reference for everything the proof depends on. Assume only what can be quoted, then show how it gives what is needed. Never call your own wording "a published theorem".
- Steps of our own papers may not be assumed in Lean.
- No Lean theorem about Len(3_1).
- Alternating links are the main topic of the ropelength paper; other results there are secondary.
- Papers: full proofs, terms defined before use, figures after their first mention, plain English. Do not change the constant in the paper without asking.
- No pull request unless asked. Do not push to the branches of others.
- State failures and gaps openly.
