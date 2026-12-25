## Idea B (longer steps) - dropped on instruction, not finished
Computed (circle.py, unit circle only): chord polygon at scale l gains about 0.039 l^2 in mean cost after mu=1/(2cos(l/2)).
The midpoint-height loss in lem:leg is first order in |slope|*l, but slope also widens the gap (h >= 2+s^2/2, heuristic),
so the net loss looks O(l^2), not computed rigorously. Moving-average version: exactly neutral on circle arcs.
No worst case over curves was explored (search.py was not run). No new constant from B.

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

## First LP numbers (computed: lp.py, ex.py; polygons, thickness estimated numerically, torus shapes only roughly tightened)
curve     L      alpha  minLP  meanLP   mean LP/L   z/2-functional /L   (60 directions)
circle    6.28   2      2      2.00     0.318       0.370
T(2,3)    34.3   5      5      5.03     0.147       0.275
T(3,4)    68.6   7      7      7.53     0.110       0.259
T(2,7)    67.0   9      9      9.00     0.134       0.272
T(2,15)   152    17     17     17.00    0.112       0.275
So the LP is essentially the arc index itself. The method is not the limit; only the universal estimate of it is.

## Ceiling (rigorous)
Unknot: R=2pi, alpha=2 (and split unlinks of unit circles: R=2pi n, alpha=2n). So no constant above pi=3.14159 is true in
R>=C*alpha for all links (also R>=C(Cr+2) for the unknot). From 2.705 at most 16% is left for a uniform statement.
This ceiling comes from trivial links only: Hopf link R=8pi (computed here: L=25.13, LP=4), ratio 0.159.
So for knotted / non-split links a much larger constant is not excluded. Conjecture: R(K)>=pi*alpha(K).

## Kills
W3 (best v / weighted v, with the z/2 functional): dead. Many far-apart unit circles with isotropic orientations have
cost(v) -> c0*L for every v. (With the LP they give exactly L/pi.)
psi(T) corrections: dead (coordinator's fact 2). Slope slack h>=2+c*s^2: only allows a small bounded psi(T), so also dead.
W4 (other projections): not pursued, heuristic only - small pieces look like parallel projection; arbitrary.
W5 (alternating only): same ceiling pi (the unknot). No better charging found.
W2: not pursued; see lp_hint.txt.
OPEN / weakest step: no universal (every thick curve) choice of kappa cheaper than z/2 is known. No constant above 2.7 proved.

## NEW: a universal bound above 2.7, R(K) >= 2.73 alpha(K) for EVERY link (proof; needs independent checking)
Idea: press less (kappa = lambda*z, lambda<1/2) and repair the few crossings that are then wrong by point bumps.
1. Straighten short arcs as in sec 3 (gamma'). Crossings of gamma' for a generic v are pairs {x,y} of gamma along v with
   r=|x-y|>=2 (lem:straight); vertical gap = r.
2. In W1 take kappa_R=kappa_L=lambda*z, and at each crossing with delta>lambda*r raise kappa_R at the over point by
   delta-lambda*r (same for L with 1-delta). A bump of height a adds at most a to V. Since lambda*r>=2lambda, only one of the
   two is positive when lambda>1/4. Vertical segments as in sec 5 (R and L together give max). Hence
   alpha <= int max(lambda|z'|,|theta'|) ds + sum over crossings (max(delta,1-delta)-lambda*r)_+ .
3. Mean over v. First term <= c(lambda)L, c(lambda)=(2/pi^2) int_0^{pi/2} Phi((lambda pi/2) sin 2t) dt, Phi as in lem:const.
   Second term: area formula for (s,s') -> (gamma(s')-gamma(s))/r: mean = (1/4pi) intint J/r^2 (...), ordered pairs,
   J=|det(T,T',rhat)| <= sin(beta), beta in [0,pi/2] the angle of the two projected lines, max(delta,1-delta)=1-beta/pi.
   With lambda=1/2-eps and a=2eps-lambda(r-2): sin(beta)(a-beta/pi)_+ <= pi a_+^2/4.
   So mean <= (1/16) intint a_+^2/r^2 <= (1/16) eps^2 * M * L  (r>=2),
   M = max length of gamma within distance rho=2+2eps/lambda of a point of gamma.
4. M <= 4(rho+1)^3/3: normal unit discs are disjoint, the tube over that length has volume pi*length and lies in the ball
   of radius rho+1.
5. eps=0.04, lambda=0.46: c <= (2/pi^2)[pi/2 + A^2 pi/8 + A^4 pi/128 + 0.029*A^6*5pi/32], A=0.23pi  => c <= 0.36163
   (series bound of lem:const, valid as A<4/5). rho=2.1740, M<=42.64, loss <= 0.00427. Total <= 0.36590 < 1/2.73.
   So alpha <= L/2.73.  Sharper layer-cake version of step 3 (repair2.py, numerical quadrature): 1/0.36525 = 2.737.
Gain is first order in eps, loss second order. Consistent with the ceiling pi (c(lambda)>=1/pi for all lambda).
Weakest points: check step 2 (bumps in W1 with vertical joints) and the area-formula normalisation in step 3.
Room left: better M, slope slack h>=2+s^2/2, better bound on neighbours at the bad angle.

## Non-split nontrivial links, C>pi ?
- Every component non-splittably linked with another has length >= 4pi (Cantarella-Kusner-Sullivan, cited from memory).
  So R >= 4pi*m (m such components), hence R >= 2pi*alpha when alpha <= 2m (e.g. connected sums of Hopf links in a tree).
- 2pi*alpha not broken by literature values recalled from memory (not verified): trefoil R/alpha=6.55, 4_1^2 6.67,
  Borromean 7.25, chain 8.28, keychain 2pi+1. Riskiest family: dense alternating weaves (heuristic ~2pi per crossing).
- Block: any bound int(turning)+... is stuck at pi, since turning counts removable loops of curvature 1; non-splitness is
  global. Need the net turn, i.e. changing the diagram (removing kinks) as well as kappa. No proof of C>pi found.

## Curvature partial theorem (rigorous from thm:view; c values by quadrature, ck.py)
c(k)=mean over v of max(|z'|/2,|theta'|) at curvature k: c(0)=.25, c(.5)=.27605, c(.75)=.3115, c(1)=.3697; convex.
- curvature <= pi/4 everywhere => R-length L >= pi*alpha.  curvature <= 1/2 => L >= 3.62 alpha.
- convexity: alpha <= L/4 + 0.11969*TC (TC total curvature). So TC <= 0.5707 L gives L >= pi*alpha; TC <= L/2 gives 3.22.
Holds for any curve of thickness 1 (any link). C>pi for every link type that has a minimiser with mean curvature < .5707.

## Minimisers (literature from memory, not checked)
Minimisers exist, C^{1,1} (CKS 2002; Gonzalez - de la Llave). Criticality with struts and kinks: Cantarella-Fu-Kusner-
Sullivan, "Ropelength criticality", G&T 18 (2014) (CFKSW 2006 is the Gehring problem, no curvature bound).
Sussmann 1995: GLOBAL shortest curvature-bounded paths are CSC, CCC or helicoidal. A contact-free stretch of a minimiser
is only a LOCAL minimiser and helicoidal arcs have no length bound I know: "bounded turning per stretch" is NOT quotable.
Dense plain weave (arcs radius 2, 60 deg): confirmed, 8.38 per crossing (perp. gap 2.000, parallel 3.46); my 2pi was wrong.

## Wild ideas
V1 tube isotopy. Any Gamma within a<1 of gamma, transverse to the normal discs, has type K; with mu=1/(2-2a) cost is
int max(mu|z'|,|theta'|) along Gamma. Proof complete only for crossings whose core points are >=2 apart (short arcs of
Gamma not treated). Coil of radius r pulled to its axis: cost 1/(4 sqrt(1-r)) per rope length, < 1/pi iff r<0.38: real gain.
But circle arcs are exactly neutral (radius shrink), and the serpentine of unit semicircles (thickness 1) only gets WORSE
under transverse scaling (serp.py: .370 -> .391 at s=.8, .501 at s=.5). So no universal gain; other Gamma not optimised.
Finer pitch in the contact planes does not help: framing cost grows like the pitch, gap fixes it at 1/(2-2a).
V2 bending the stack: DP allows any diagram, so freedom is total (min = alpha); a projection adapted to planar curvature-1
rope gives exactly L/pi (circle), below that one needs cancelled turning, i.e. a changed diagram. No estimate found.
V3/V4 open book, cones: angle swept round an axis bounds BRAID index, and alpha>=2b goes the wrong way. Dead.
V5 surgery: cutting changes the type with no control of alpha. Not pursued (heuristic kill).
V6 regions/state circles of a projection: any count from a geometric projection is ~ crossing number ~ L^{4/3}. Dead.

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

## Above pi, average cost task: target FALSE at l=3, and component lengths settled
Counterexample (hx.py): helix curvature 1, r=.862, rise 2.167 per turn (nearest turns 2.002 apart, admissible).
l=3, lambda=.6006: cost .32578 (Monte Carlo .32615) > 1/pi=.31831. Already .3207 at lambda=.56; .3138 at .5.
Every point of a long coil has this cost, so no averaging inequality can help. Larger windows (hx2.py, computed only):
(l,lambda) = (3.14,.6006) .3192; (3.2,.617) .3182; (3.35,.62) .3105; (3.5,.63) .3028 (helices only; gap unproved there).
Component length (checked in the CKS text): non-split link with >=2 components => every component >= 4pi.
 lk != 0: AC(K,L)>=|lk|>=1. lk = 0: AC >= chi_-(K,L) (Prop. 20), and chi_- >= 1, else K bounds a disc missing the
 other components (split; annuli to other boundary tori can be normalised away by coherent orientation).
 Theorem 21: Len >= 2pi(1+sqrt(AC)) >= 4pi. Nontrivial knots: Theorem 19, >= 4pi+2pi^2. CKS itself notes chi_- = 1
 for Whitehead and Borromean. So no extra hypothesis is needed (all non-split alternating links included).

## Average cost above pi (l=3.4, lambda=.53; all numerical, no proof)
No rope found breaks 1/pi. Attempts at a proof route:
- Second moments (splp.py, splp2.py): mean cost bounded by an LP over window states + spectral measure of T, with
  mean chord^2>=4 on [pi,3pi]. Value .329-.336 > .318. Cannot work: circle windows (88%) mixed with straight windows
  (12%) give the same second moments as a helix, although no rope realises the mixture.
- Pointwise admissible window (pw.py): .337 (l=3.4), .3335 (3.8), .3297 (4.4). Fails.
- Two points s, s+h, h in [pi/2,pi] (seg.py 1): .3365. Fails (both windows can be near-circle: serpentine).
- Segment average over length pi/2, pi, 2pi (seg.py 0): worst .2997, .2973, .2953. This is the statement to prove:
  (2/pi) int_s^{s+pi/2} C <= .30 for every admissible piece (curve length l+pi/2 ~ 5).
Near pairs with the smaller lambda: not done.

## Local Gram relaxation with branching (gr.py, gr2.py, gr3.py; numerical only)
A Gram matrix of unit tangents on a piece = a curvature<=1 curve in R^d, so the relaxation was tested by local search
on such curves (d=3,6,8), chord>=2 for separation >= pi, window cost evaluated EXACTLY from the Gram data (no linear
bounds, so no mixture). piece length l+H.
 l     lambda H     samples  worst mean found
 3.40  .53    pi/2  3        .3086
 3.40  .53    pi/2  5        .3076
 3.40  .53    pi/2  13       .3120
 3.40  .53    pi    9        .3009
 3.40  .52    pi/2  4 / 13   .3055 / .3110
 3.14  .52    pi/2  3        .3166   (limit .31831)
d=8 is no worse than d=3: going to R^N costs nothing visible. CORRECTION: seg.py's .2997 (H=pi/2) was under-optimised;
the value is about .312. Fixed all-circle data (tau, D at circle values) is infeasible: D^2 = Schur minimum forces exact
arcs, overlapping windows give one circle, whose long chords are < 2.
Certification: not built. No SDP solver run. Margins .006-.017 minus repair need fine boxes in 3 numbers per window
(tau^2, D^2, <dT,D>) and at least 3 windows, i.e. >= 9 dimensions, each leaf an SDP with 40+ nodes. Judged too large.
