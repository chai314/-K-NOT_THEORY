# Push27 / idea A: result

**No improvement. Best constant with proof stays 1/c0 = 2.70 (the paper). No better numerical constant either.**
Scripts: check.py (output check.out), chatter.py.

## A: kappa = z/2 + psi_R(T), z/2 + psi_L(T) -- dead (proved)
Per unit length, fixed (T,N,k): 1/2(|z'/2 + dpsi_R - theta'| + |z'/2 + dpsi_L + theta'|).
The worst case over (T,N,k) is at least the average over rotations about v; the cost is convex in psi,
so the rotation-averaged psi(a), a=<T,v>, is at least as good. (The crossing constraints are linear and
rotation invariant, so they survive averaging.) Then dpsi = psi'(a) k q sin(beta), q=sqrt(1-a^2),
z'=a, theta' = k cos(beta)/(pi q), and beta is uniform. Pair beta with -beta: z', theta' are unchanged,
dpsi changes sign; by convexity the mean is >= the value with dpsi=0.
Hence psi=0 is optimal whatever the slack in the crossing condition (one-strand, two-strand, or delta rule).

## Relaxed rule (correct, but cannot help through psi)
H = +-theta + ceil(c + kappa -+ theta). R needs kappa1-kappa2 >= delta, L needs >= 1-delta,
delta = frac(theta1-theta2). 0 violations in 200000 random trials. It cannot lower mu below 1/2:
two horizontal strands at gap 2 crossing at a tiny angle have delta near 0 or 1.

## A2: smoothed height kappa = mu (w*z), projection and theta unchanged -- dead (proved, up to the limit)
Zigzag of curvature-1 arcs of length eps with alternating turn (a near-straight strand, |T'|=1 a.e.).
As eps -> 0: m = w*T -> T, z' smoothed -> <T,v>, while |theta'| = |<B0,v>|/(pi q^2) is unchanged.
So the mean over v of max(mu|<m,v>|, |theta'|) -> c0(mu) >= c0, for every fixed kernel w.
Also mu >= 1/2 is forced by straight horizontal strands. So the sup over curves is never below c0.
chatter.py: cost 0.369-0.370 for eps in {1,.3,.05,.005}, ell in {.5,1}.

## Not proved, only a lead: smooth the WHOLE curve (w*gamma), projection included
This removes the zigzag. Heuristics (box kernel, width l):
- circle: rho = sin(l/2)/(l/2); w*gamma has radius rho, so nothing is gained from the circle alone
  unless the crossing gap after smoothing stays >= 2 - (less than 2(1-rho)).
- pairs with arc separation > pi + l: minimality of the distance gives gap >= 2 - O(l^4).
- pairs with arc separation near pi (semicircle ends): only one side of the window is constrained;
  heuristic loss l^2/24, against l^2/12 for 2(1-rho). Net gain would be about 0.002 l^2 in c0 (2.72 at l=1).
Gaps: the loss bound; the case near separation pi (straightening with smoothed curve of curvature
up to 1/rho); intermediate-frequency curves (tradeoff rho^2 <= 1 - k^2 l^2/12 is only heuristic);
isotopy. Treat as speculation.

## Side finding: a one-strand gap lemma is false near arc separation pi
If x, y=x+hv have both arcs >= pi+pi/2, comparison with the circle bending away (system R'=2p,
p' <= 1+sqrt(R-p^2), quasimonotone) gives h >= -q+sqrt(q^2+8). For an arc of length exactly pi this
fails: planar arc with vertical start tangent, h = 2.544 < 2.828 (check.py). The paper only uses gap 2,
so the paper is not affected.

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

Smoothing: z-smoothing still gains nothing with repair (chattering leaves the main term unchanged).

## Repair-only status before switching to the barycentre route
Proved (analytic): 2.737 (lambda=.455, above). Radial-weight LP on the normal discs (verify*.py, proof275.py) plus x's own
arcs (distance < 2) removed from the volume: numerically 2.750 at lambda=.444, but the box certificate did NOT close
(a few thin boxes fail by ~0.1%), so 2.75 is not certified. An angular weight (factor from x's tangent) might give ~2.753.
UPDATE: the certificate closed (proof275.py 0.4439, output p0.4439.out: 0 failing boxes, total 0.363610 < 1/2.75).
So 2.75 is certified by floating-point box bounds (not interval arithmetic).

# Barycentre route: worst window PROVED, R >= 2.83 alpha modulo near pairs (other agent)

p(s) = mean of gamma over [s-l/2, s+l/2], l = pi, per unit ORIGINAL length. lambda = 1/sqrt(4-l^2/6) = .65163, rho = 2/pi.
M = p' = mean of T, m=|M|, M' = (T2-T1)/l, k=|M'|, a = <M,v>/m. z_p' = m a, |theta_p'| <= k |cos b|/(pi m sqrt(1-a^2)).
F(m,k) = mean over v of max(lambda m |a|, k|cos b|/(pi m sqrt(1-a^2))). Increasing in k, convex in m.
Window lemma:
 (1) m >= rho:  m^2 >= l^-2 int int cos|u-w| = rho^2.
 (2) k <= rho:  angle D(T1,T2) <= l, so |T2-T1|/l <= 2 sin(l/2)/l.
 (3) m <= 1-(D-2 sin(D/2))/l, D = 2 asin(k l/2).  Proof: e=M/m, angles d_i of T_i to e, d1+d2>=D; shrink to sum D;
     <T(u),e> <= cos((d1-u)_+) near one end, cos((d2-l+u)_+) near the other; int(1-cos) >= sum(d_i - sin d_i)
     >= D-2 sin(D/2) by convexity.
 Then F <= F(rho,rho): k<=.57: F(m,k) <= max(F(rho,.57),F(1,.57)). k>.57: m <= m1=.8638, F <= max(F(rho,rho),F(m1,rho)).
 F(rho,rho) <= .353218 (paper's series, x=lambda rho=.41478), F(1,.57)=.35161, F(.8638,rho)=.33298 (1D quadrature).
Hence alpha <= .353218 L, R >= 2.831 alpha, GIVEN gap >= sqrt(4-l^2/6) at every crossing of p and isotopy
(far pairs: barycentre lemma, needs centres >= pi+l apart; near pairs not done here).
Window length 3.25: 2.8345 (numerical sup only). With repair (count N(r) <= 4/3 (r+l/4+1)^3): 2.8416 numerical.
A moment count N <= 8/15 K'^{5/2}/(K-r^2-l^2/12), K'=K+1/2+sqrt(K)/2, is smaller (about 32 vs 49): est. 2.846, not run.
Kernels: among symmetric unimodal w the box is best (E cos U = E sinc H, V = E H^2/3, sinc(sqrt t) convex, so mixtures
of boxes have larger lambda*rho). Non-unimodal kernels lose the bound |M'| <= rho. 2.9 is not reached this way.

# Referee of push27/B items (a)-(g): no gap found
(d) checked line by line: short arc unique (components >= 2 pi, sigma* < pi); other components and pairs with sigma > sigma*
are >= m apart, so |q-a| <= h < m and |a_i-a_j| <= h_i+h_j < m force short, hence monotone, arcs (b applies to every short
pair, not only vertical ones); common end point case goes through since <p', chord> > 0 at the ends too.
curves.py (circle, stadia, two coils, trefoil, 3105 random thick open curves, l=2.9): gap >= B (to -6e-4, discretisation),
short arcs monotone, width below bound, no failure.
Sharpening: lambda below 1/g plus moment count N(rho) <= (8/15)K'^{5/2}/(K-rho^2-l^2/12), K'=K+1/2+sqrt(K)/2 (total.py):
 width r sigma^2/8 (proved): l=2.9, lambda=.6043, total_old.py -> 2.8078.  With a 1-D ODE width bound (width.py,
 numerical table): 2.8106. Near repair cannot vanish: sigma* < pi and the circle gap 2r < g.

# pi target / angle-dependent gap
- ang.py (independent SLSQP, 2 seeds) reproduces the data: least gap l=3: 1.934 (beta=0) .. 1.629 (beta=.5), lambda .517;
  l=pi: 1.926 .. 1.594, lambda .519.  NOT PROVED.
- Proven but not sufficient: for any measure preserving pairing phi, |p-q|^2 >= 4 - Var(a-b o phi), and by Wirtinger
  Var <= (l/pi)^2 E|T1 - T2~|^2. Gives gap 2 for parallel translates; no uniform bound for general curved windows.
  Obstacle: beta=0 only fixes the projections; M1, M2 may have different slopes, and the windows may bend apart.
- Adversary (adv.py): helix of curvature 1, R=.862, satisfies (*). l=3 window cost: lambda=.6325: .3302; lambda=.6006:
  .3258 (both > 1/pi); lambda=.517: .3157 < 1/pi (margin .0026). So the earlier search values .305 miss a worse rope.

# Matched-pair lemma (coordinator's path form)
PROVED: for any measure-preserving matching of the two windows (either orientation), Z=Y-X, W_h = horizontal part of
Z - mean Z: if |W_h|<2 on the whole window, then <Z,v> has one sign, >= sqrt(4-|W_h|^2), so G >= mean sqrt(4-|W_h|^2).
NUMERICAL worst case of that bound, beta=0, best of the two orientations (hor2.py, local search): l=3: 1.743
(lambda .574), max|W_h|=1.97; l=pi: 1.703 (.587) but max|W_h|=2.07>2 (argument needs care); l=3.6: 1.60.
One orientation only (hor.py): 1.695 at l=3. Worst: one strand with averaged tangent vertical (projected mean 0).
Matched pairs with the full 3-D constraint (diagf.py, no floor on |M_h|): lambda .531 (l=3), .535 (3.1), .552 (3.4).
(With the floor |M_h|>=.2: .5205, .523, .531, .544 at l=3.8.) NOT PROVED.

# True payment vs Phi (numerical, local search, h=.2; run_near.py, run_far.py, hor3.py)
l=3, near pairs from sigma=2.8: int true P: lambda .53: .00047 (Phi .01076); .575: .00010 (Phi .00597).
Far pairs, two-window search, lambda .53 and .55: no violating configuration found (payment 0).
Horizontal bound with floor mu0 on both projected means: mu0=.2: G=1.799 (lambda .556); mu0=.4: 1.875 (.533); no floor 1.743.
Degenerate set estimate: det <= mu0, ρ>=1.74, lambda .533: far payment about .0015 (uses the unproved horizontal value 1.74;
with barycentre gap 1.58 it is about .008). l=2.8 near not run.
Neither route is a proof above 2.85 yet.

# Proved total (proved.py): 2.8078 (l=2.9, lambda=.6044), floating point. Near repair removed entirely: only 2.83.
# So the total stays below 2.82. lemmas.tex has the proved additions.
