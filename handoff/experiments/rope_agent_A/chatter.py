# zigzag of unit-circle arcs of length eps (alternating turn), box smoothing of width ell; mean over v of max(|<m,v>|/2,|theta'|)
import numpy as np
rng=np.random.default_rng(0); n=400000
v=rng.normal(size=(n,3)); v/=np.linalg.norm(v,axis=1)[:,None]
def T(s,eps):   # planar, triangle-wave angle, slope +-1
    g=np.abs(((s+eps/2)%(2*eps))-eps)-eps/2
    return np.stack([np.cos(g),np.sin(g),0*g],-1), np.where(((s+eps/2)%(2*eps))<eps,-1.,1.)
for eps in (1.0,0.3,0.05,0.005):
    for ell in (0.5,1.0):
        s=rng.uniform(0,2*eps,n); t,sg=T(s,eps)
        m=0
        for r in (np.arange(64)+.5)/64*ell-ell/2: m=m+T(s+r,eps)[0]/64
        dT=sg[:,None]*np.stack([-t[:,1],t[:,0],0*s],-1)
        th=np.einsum('ij,ij->i',np.cross(t,dT),v)/(np.pi*(1-np.einsum('ij,ij->i',t,v)**2))
        c=np.maximum(np.abs((m*v).sum(1))/2,np.abs(th)).mean()
        print(f"eps={eps} ell={ell} cost={c:.4f} 1/cost={1/c:.3f}")
