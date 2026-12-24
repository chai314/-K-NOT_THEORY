# Improving the constant 2.7: working notes

Not part of the paper. Not checked in Lean and not reviewed by a human expert. The published draft and the Lean proof use 2.7.

Claim: R(K) >= 2.80 alpha(K) for every link, so R(K) >= 2.80 (Cr(K)+2) for non-split alternating links.
Replace the rope by its moving average over a window of length l = 2.8, press the heights by 1/sqrt(4-l^2/6), straighten
near pairs up to arc separation 2.71, and repair the few remaining close crossings with bumps.
The full proof is in `proof_2_8.tex`; `verify_2_8.py` checks its numbers with interval arithmetic (0.357137 < 5/14, a very small margin).
The proof was written and read by AI only. The notes below are the earlier sketch.

- `check_near.py`: adversarial search for near pairs; it found nothing below the claimed gap bound.
- `check_final.py`: second, separately written computation of the constants (2.764, 2.789, 2.800, 2.803 for l = 2, 2.5, 2.8, 3).

No constant above pi holds for all links (unit circle: length 2 pi, arc index 2).

## W1: the relaxed rule and the LP (proved)
Diagram D of K, projected direction theta (half-turns), turns in (-1,1) at joints. Let kappa_R,kappa_L be any reals at the
crossing points with, at each crossing (o over u), delta=frac(theta_o-theta_u):
kappa_R(o)-kappa_R(u) >= delta, kappa_L(o)-kappa_L(u) >= 1-delta. Theta_e = total signed turning along the stretch e of rope
between consecutive crossing points. Then
  alpha(K) <= V(D) = 1/2 sum_e ( |d_e kappa_R - Theta_e| + |d_e kappa_L + Theta_e| )      (loop with no crossing: |its rotation|).
Proof. Put H_R=theta+n, n=ceil(kappa_R-theta+c) at crossing points, one c; choose n monotone in between (integer steps).
Then n_o-n_u >= ceil(theta_u-theta_o), so H_R(o)>H_R(u): the diagram is kept. At a joint X=dn, D=dH=X+t with |t|<1, so
sgn D = sgn X unless X=0: the half-twist count of lem:joint is |X|. Monotone n gives |n_b-n_a| per stretch; its mean over c
is |x_b-x_a| (x=kappa-theta), since it takes two consecutive integers. Same for L with H=-theta+n. Use cor:fr.
This contains thm:view (kappa=z/2) and needs no thickness, gap or heights: it is a statement about diagrams.

## BARYCENTRE LEMMA (proved, one line) - answers "can moved strands cross?"
If all points a of an arc set A and b of B satisfy |a-b|>=2, and p=E a, q=E b for probability measures on A, B, then
   |p-q|^2 = E|a-b|^2 - Var a - Var b >= 4 - V_A - V_B.
So any rope moved to barycentres of its own pieces keeps gap sqrt(4-V_A-V_B). (Applies when the windows are not joined
by short arcs, i.e. arc distance >= pi + window; nearer pairs must be checked directly.)
- Unit semicircle -> its diameter: V=1-x^2<=1. Gap >= sqrt2 against another moved bend, sqrt3 against unmoved rope.
  bends.py (485 random starts) attains sqrt2. The straight homotopy has variance V t(2-t)<=V, so it is an isotopy.
  Chain of semicircles with diameters on one line (serpentine, planar or not): neighbours project monotonically.
  All pairs moved: alpha <= (1/sqrt2)*(1/2)*(2/pi) L = 0.2251 L, so L >= 4.44 alpha (< 1/pi). The blocking example is gone.
  Mixed with unmoved rope: kappa is one global lambda*z. lambda=1/sqrt2 overcharges the unmoved parts; lambda=1/2 plus
  bumps needs a density bound (crude M=36 gives 0.225+0.097 for moved/moved, just above 1/pi). NOT closed.
- Helix, curvature 1, radius r, h^2=r-r^2, turns >=2 apart (r in [.114,.886]) -> axis. Window phases +-pi/2:
  V = r^2 + pi^2 h^2/4, cost per length sqrt(1-r)/(2 sqrt(4-2V)) <= 0.253 < 1/pi (all r).  (L >= 3.9 alpha for coils.)
- Circle arc radius 1 -> radius rho: V=1-rho^2, cost ratio rho/sqrt(2+2 rho^2) < 1/2, -> 0: only turning remains, 1/pi.
  So closed-circle-like parts reach exactly pi, not more.
- Also for the 2.7x line: moving average over length l has V<=l^2/12, gap >= sqrt(4-l^2/6) ~ 2-l^2/24
  (twice better than chord distance bound 2-l^2/12).
NOT DONE: a flattening rule for a general curvature-1 rope (which windows), near-along-rope pairs in general,
mixed global lambda, random curves.

## Whole-rope moving average: near pairs and isotopy closed -> R >= 2.80 alpha for EVERY link
(proof by me, not checked by anyone else; final numbers from 1-D quadratures, full.py)
p(s)=mean of gamma over [s-l/2,s+l/2], l<=pi, r=sin(l/2)/(l/2), g=sqrt(4-l^2/6), lambda=1/g. sigma = shorter arc separation.
(a) |p'|=|chord|/l >= r (Schur), |p''|<=r: p is C^2 and regular.
(b) sigma<=sigma1: <p'(u),p(s')-p(s)> >= F(u-s)+F(s'-u) >0, F(x)=int_0^x E cos(min(|w+D|,pi))dw, D=b-a, a,b uniform in
    the window. sigma1 = first zero of F (2.93 at l=2.8).
(c) sigma<=pi: |p(s+sigma)-p(s)| >= 2 sin(sigma/2) r (dot with T(mid), same a on both sides; circle is equality).
    sigma>pi: |p-q|^2 >= E 4sin^2(min(sigma-|D|,pi)/2) - l^2/6 (lemma; arc distance of a,b >= min(sigma-|D|,pi)).
    So gap B(sigma) >= max of these, and = g for sigma >= pi+l.
(d) Straightening: call a pair short if sigma<=sigma* (<=sigma1). Short arcs of p are monotone. Width: farthest point a
    from the vertical line has p'(a) perp e, |p'(u)-p'(a)|<=r|u-a|, so h<=r sigma*^2/8. lem:discs/lem:straight go through if
    2h < m = min B over sigma>=sigma* (then h<m, h_i+h_j<m force short, hence monotone, arcs). sigma*=2.714: 2h<m=1.297.
(e) Isotopy: window t*l, t in [0,1]: p_t regular by (a); injective by (b) for sigma<=sigma1(t l) and by (c) (B>0) else.
(f) Crossings with sigma>=pi+l need no repair. sigma in [sigma*,pi+l]: bumps as before, mean cost per length
    <= (2/16) int_{sigma*}^{pi+l} (1-lambda B)_+^2/B^2 dsigma  (lambda B >= .79 here).
(g) Height/turn cost, worst window: x=|p'|, Q=|p''_perp|/x, phi=angle between T at window ends. |p''|=2 sin(phi/2)/l, and
    r <= x <= 1-(phi-2 sin(phi/2))/l  (angle(T(t),e) >= alpha_end - distance to that end, alpha_+ + alpha_- >= phi,
    alpha-sin alpha convex). Cost C(x,Q) increasing in Q, convex in x with Q=y/x, so it is <= a one-variable max over phi
    at the two ends of the x range. Numerically that max is at phi=l, the circle. So "circle is worst" is proved up to a 1-D check.
 l     circle cost  repair   total     constant
 2.0   .36161       .00018   .36180    2.764
 2.5   .35789       .00067   .35856    2.789
 2.8   .35560       .00150   .35710    2.800
 3.0   .35412       .00264   .35676    2.803
 pi    .35311       .00406   .35717    2.800
Weakest: (d) (re-read lem:discs, lem:straight line by line), and no certified arithmetic for sigma1, B, the phi-maximum.
Room: (d) is what forces repair; a sharper width bound would give up to 2.824 at l=3.

## Repair lemma (bumps), with the weaker bound 2.73

## STATUS (repair lemma) -- supersedes "no improvement" above

**R(K) >= 2.73 alpha(K)** (analytic bound 2.737), modulo the lemma's checks below.
Numerical only: 2.75 (disc LP, repair_lp.py).

Lemma checks:
- bumps cost h in total only if at most one structure needs one: true when kappa-difference >= 1/2
  (holds: lambda*gap >= 2*lambda = 0.91). Otherwise cost is (delta-d)_+ + (1-delta-d)_+.
- a bump is put on the one step of the upper strand containing the crossing; small steps hold at most one
  crossing; no crossing is at a vertex or on a vertical segment (paper's generic shift). The case of a third
  point on the line of a vertical segment (triple point) is a null set of v (Sard); say so in the paper.
- short double pairs (distance < 2) are straightened as before; crossings left have gap >= 2 and are a subset.

Analytic bound, lambda = 0.455. u=min(delta,1-delta), sin(pi u) is the projected angle factor in |det|.
  sin(pi u)(1-u-d) <= pi (1-d)^2/4.  So repair per unit length <= int g dN, g(r)=(1-lambda r)_+^2/(16 r^2),
  N(r) <= 4/3((r+1)^3-1) (tubes of radius 1 in the shell [1,r+1]).
  <= g(2)*104/3 + int_2^{1/lambda} 4(r+1)^2 g dr <= 0.004388+0.000300 = 0.00469.
  main = 1/pi + pi l^2/16 + pi^3(2l)^4/16384 + 0.29 pi^5(2l)^6/131072 <= 0.36065.
  total <= 0.36534 < 1/2.73.
Weaker points: the only use of the other strands is the volume count; main series bound needs pi*lambda/2<=4/5 (0.715 ok).


## Above pi for non-split nontrivial links: numerical evidence, NOT proved

In a non-split link other than the unknot every component should have length >= 4 pi (Cantarella-Kusner-Sullivan, Theorem 10, for
linked components; the other cases are treated in the update below). Then points with arc separation in [pi, 3 pi] are >= 2 apart, so no long stretch can stay near a unit circle.
Adversarial search over screw-periodic ropes, limit 1/pi = 0.3183 (`abovepi.py`, `search_above_pi.py`, `search_gap.py`):

| l | least gap used | worst cost found | straight rope |
|---|---|---|---|
| 3.0 | 1.665 (search) | 0.3047 | 0.3003 |
| 3.2 | 1.62 (search) | 0.3033 | 0.3086 |
| 2.9 | 1.612 (proved lemma) | 0.3204 | 0.3102 |
| 3.0 | 1.581 (proved lemma) | 0.3204 | 0.3162 |

So the proved gap lemma is just too weak. Needed: a sharper least gap (about 1.66 at l = 3), a proof of the worst average cost, and the near-pair repair.

### Update: the crossing angle, and a coil that the first search missed

The first table above is NOT reliable: a coil of curvature 1 (radius 0.862, rise 2.167 per turn) is admissible and costs 0.3258 at l = 3
with lambda = 0.6006, more than 1/pi. The random search had missed it.
But a crossing with angle beta needs only lambda*gap >= 1 - beta/pi, and the small gaps occur at large beta (`search_gap_angle.py`).

| l | lambda needed (search) | straight rope | this coil | worst rope found (`search_above_pi_coils.py`; l = 3.1, 3.4, 3.8) |
|---|---|---|---|---|
| 3.0 | 0.511 | 0.255 | 0.3150 | 0.2955 (l = 3.1) |
| 3.4 | 0.513 | 0.257 | 0.2965 | 0.2843 |
| 3.8 | 0.517 | 0.259 | 0.2725 | 0.2678 |

These are costs before the repair of near pairs. Still not proved: the angle-dependent gap, the average cost, near pairs for this lambda.
Components of a non-split nontrivial link have length >= 4 pi, by Theorem 21 with Proposition 20 and Theorem 19 of
Cantarella-Kusner-Sullivan (this includes the Whitehead link).

### Average cost: what second moments can and cannot do

`lp_average_cost.py` bounds the mean window cost by a linear program over the law of (|T(s+l/2)-T(s-l/2)|, chord) and the spectrum of T.
It uses curvature <= 1 and chord >= 2 on [pi, 3 pi]. It works on a grid with floating point, so its values are not certified.

| l | 3.2 | 3.9 | 4.6 | 5.5 | 6.0 | 6.6 | 7.2 |
|---|---|---|---|---|---|---|---|
| lambda = 0.52 | 0.3305 | 0.3233 | 0.3195 | 0.3173 | 0.3169 | 0.3168 | 0.3176 |
| lambda = 0.55 | 0.3344 | 0.3267 | 0.3225 | 0.3199 | 0.3192 | 0.3189 | 0.3192 |

The limit is 1/pi = 0.3183, so the best value leaves no useful room for near pairs: this method alone does not give a bound above pi.
The extremal solution is a mixture of about 88% nearly closed circles and 12% straight rope; no rope has these windows.
Every convex relaxation in the second moments allows such mixtures. Next idea: split into cases by the size of a few chords.
Windows with l > pi would also need new proofs that the averaged rope is embedded and has the same type.

### Status of the route above pi: stopped at the average cost

The case splitting was tried and does not give a feasible proof; see `AVERAGE_COST_ATTEMPTS.md`. Local searches (l = 3.4, lambda = 0.53)
find a worst mean cost of about 0.312 over stretches of length pi/2 and 0.301 over length pi; the limit is 0.3183.
Splitting by one or two windows with a concave majorant gives at least 0.3265 and 0.3204, too much.

Proved for the gap: for any measure-preserving matching of two windows with horizontal difference |W_h| < 2 everywhere,
gap >= mean of sqrt(4 - |W_h|^2). Its worst case is not proved; a search gives lambda about 0.575 at l = 3.
With the present repair estimate this gives only about 2.82 for all links (`total_with_repair.py`, floating point).

### The true repair cost (search, step 0.2 in the separation, l = 3; scripts in `repair/`)

| lambda | integral of the largest payment found | estimate Phi in the proof | constant for all links with the first value |
|---|---|---|---|
| 0.53 | 0.00047 | 0.0108 | about 2.91 |
| 0.575 | 0.00010 | 0.0060 | about 2.88 |

So Phi is 23 to 60 times too large. This is a local search, not a proof. Halving Phi at lambda = 0.574 would already pass 2.85,
if the worst case of the gap is also proved. For the route above pi at l = 3 the coil leaves a margin of only 0.0004.

### Outcome: the constant stays 2.8

The best total with a written argument is 2.8078 (l = 2.9, lambda = 0.6044; floating point, `repair/proved.py`), too little to replace the certified 2.80.
`repair/lemmas_unchecked.tex` has the matched-pair lemma, a bound for the length of rope near a point and the payment for far crossings;
nobody but its author (an AI agent) has checked it.
Open, and needed for more: a proof that |W_h| < 2 (search: at most about 1.97 at l = 3), a bound for E|W_h|^2 (together about 2.82),
and the true near-pair payment (then about 2.88).
