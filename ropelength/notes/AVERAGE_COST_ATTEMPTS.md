# push27/B: clean account (older notes: history.md)

## Proved (written arguments; only proof.tex has had a second reader)
1. R(K) >= 2.8 alpha(K) for every link (proof.tex, verify.py with interval arithmetic).
2. Diagram rule: any kappa_R, kappa_L with over-minus-under >= delta resp. 1-delta bounds alpha (in proof.tex).
3. Barycentre lemma: |Ep-Eq|^2 = E|a-b|^2 - Var a - Var b.
4. alpha <= L/4 + 0.1197*TotalCurvature (from thm:view; constants by quadrature). Curvature <= pi/4 gives L >= pi*alpha.
5. No uniform constant above pi for all links (unknot: R=2pi, alpha=2). Hopf link has R=8pi, so non-split links are
   not limited by this.
6. Non-split, >= 2 components: every component has length >= 4pi (CKS Theorem 21 + Proposition 20, as read in
   the text; Freedman-He is quoted there). Nontrivial knots: CKS Theorem 19.

## Computed only (local search or quadrature; a local search gives lower estimates of a maximum)
- l=3, lambda=.6006: a coil (r=.862) costs .3258 > 1/pi. So averaging fails there.
- l=3.4, lambda=.53, worst mean over a stretch: pi/2: .312; pi: .301. (.2997 reported earlier for pi/2 was wrong.)
- Periodic ropes (push27/C/above4.py, other agent): .2955 (l=3.1), .2843 (l=3.4), .2678 (l=3.8), with lambda ~ .51.
- WITH ZERO REPAIR these values would allow: 3.32 (stretch pi, lambda=.53), and 3.38 / 3.52 / 3.73 (periodic,
  l=3.1 / 3.4 / 3.8). None of these is a theorem. Needed and unproved: the smaller lambda (angle-dependent gap),
  near-pair repair, and the average-cost inequality (and for l>pi the lemmas of proof.tex).

## Attempts to prove the average-cost inequality, all failed
- Second moments / spectrum: .329-.336 (circle and straight windows mix). One window, two points: .337.
- Gram relaxation of a local piece (= curves in R^d) with exact cost: good (.301-.312), but no certificate: needs
  branching in >= 9 dimensions.
- Majorant idea (mj.py, mj2.py; l=3.4, lambda=.53, stretch pi, 9 samples, R^8): replace cost by its concave majorant
  in (tau^2,D^2) on the range allowed by a reference window. One middle window: worst >= .3265. Two windows at pi/4
  and 3pi/4: >= .3204. Both above 1/pi = .31831: REFUTED for 2 and 4 numbers. Reason: |tau'| <= 2 gives almost no
  restriction at shifts above about 1.
- Fixed all-circle data is infeasible (proved: D at the Schur minimum forces a planar arc on each window; overlapping
  windows give one circle, whose chords beyond pi are < 2). This gives no quantitative margin.
