# proved ingredients: B's gap/window/width + moment count for far bumps. Upper Stieltjes sum for far.
exec(open('/tmp/claude-0/s/273634753458/scratchpad/push27/C/final.py').read().split("for l in(2.,")[0])
from math import pi,sin,sqrt
import numpy as np
def N(rho,V):
    K=np.linspace(rho*rho+V+.3,rho*rho+V+14,800); Kp=K+.5+np.sqrt(K)/2
    return (8/15*Kp**2.5/(K-rho*rho-V)).min()
for l in (2.8,2.85,2.9,2.95,3.0):
    r=sin(l/2)/(l/2); g=sqrt(4-l*l/6); V=l*l/12
    S=np.linspace(1.5,pi+l,2500); b=np.array([B(s,l) for s in S]); m=np.minimum.accumulate(b[::-1])[::-1]
    i=np.max(np.nonzero((S<=pi)&(2*r*S**2/8<m)&(S<=2.86))[0]); dS=S[1]-S[0]
    best=None; bestfar=None
    for lm in np.arange(1/g-.04,1/g+1e-9,.001):
        f=np.maximum(1-lm*b[i:],0)**2/b[i:]**2/8
        near1=f[S[i:]<=pi].sum()*dS; near2=f[S[i:]>pi].sum()*dS
        R=np.linspace(g,max(g,1/lm),161); F=(1-lm*R)**2/(16*R*R); far=sum(N(x,V)*(a-c) for x,a,c in zip(R[1:],F[:-1],F[1:]))
        c=float(C(lm*r,1)); 
        tot=c+near1+near2+far
        if best is None or tot<best[0]: best=(tot,lm,c,near1,near2,far)
        if bestfar is None or c+far<bestfar[0]: bestfar=(c+far,lm)
    t,lm,c,n1,n2,far=best
    print(f"l={l} sig*={S[i]:.3f} lam={lm:.4f} window={c:.5f} near<pi={n1:.5f} near>pi={n2:.5f} far={far:.5f} const={1/t:.4f} | if near repair were 0: {1/bestfar[0]:.4f}",flush=True)
