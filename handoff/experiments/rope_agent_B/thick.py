import numpy as np
def length(cs): return sum(np.linalg.norm(np.roll(X,-1,0)-X,axis=1).sum() for X in cs)
def thickness(cs):
    X=np.vstack(cs); T=[]; R=np.inf; comp=np.concatenate([[c]*len(x) for c,x in enumerate(cs)])
    for x in cs:
        a=np.roll(x,1,0); b=np.roll(x,-1,0)
        u=x-a; w=b-x; lu=np.linalg.norm(u,axis=1); lw=np.linalg.norm(w,axis=1)
        ang=np.arccos(np.clip((u*w).sum(1)/lu/lw,-1,1))
        R=min(R,np.min((lu+lw)/2/np.maximum(ang,1e-12)))
        t=b-a; T.append(t/np.linalg.norm(t,axis=1)[:,None])
    T=np.vstack(T)
    D=X[None]-X[:,None]; d=np.linalg.norm(D,axis=2); np.fill_diagonal(d,np.inf)
    dn=D/d[...,None]
    c1=(dn*T[:,None]).sum(2); c2=(dn*T[None]).sum(2)
    # doubly critical: local minima of distance in both indices
    nxt=[];prv=[]; o=0
    for x in cs:
        i=np.arange(len(x))+o; nxt+=list(np.roll(i,-1)); prv+=list(np.roll(i,1)); o+=len(x)
    loc=(d<=d[nxt])&(d<=d[prv])&(d<=d[:,nxt])&(d<=d[:,prv])
    o=0; far=np.ones_like(d,dtype=bool)
    for x in cs:
        n=len(x); h=np.linalg.norm(np.roll(x,-1,0)-x,axis=1); a=np.r_[0,np.cumsum(h)]; L=a[-1]; a=a[:-1]
        g=np.abs(a[:,None]-a[None]); g=np.minimum(g,L-g); far[o:o+n,o:o+n]=g>np.pi*R; o+=n
    loc&=far
    if loc.any(): R=min(R,d[loc].min()/2)
    return R
def normalise(cs):
    r=thickness(cs); return [x/r for x in cs]
