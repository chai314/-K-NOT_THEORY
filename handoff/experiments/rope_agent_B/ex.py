import numpy as np,time,pickle
from lp import *
from thick import *
def torus(p,q,R,r,N):
    t=np.linspace(0,2*np.pi,N,endpoint=False)
    return np.stack([(R+r*np.cos(q*t))*np.cos(p*t),(R+r*np.cos(q*t))*np.sin(p*t),r*np.sin(q*t)],1)
def best_torus(p,q,N):
    best=None
    for R in np.linspace(1.5,9,26):
        for rr in np.linspace(.2,.95,16):
            X=normalise([torus(p,q,R,R*rr,N)]); l=length(X)
            if best is None or l<best[0]: best=(l,X,rr)
    return best
def sph(n):
    i=np.arange(n)+.5; z=i/n; phi=i*np.pi*(3-5**.5); r=np.sqrt(1-z*z)
    return np.stack([r*np.cos(phi),r*np.sin(phi),z],1)
def run(name,X,nv=60,tl=10):
    l=length(X); vals=[];old=[];cr=[];t0=time.time()
    V=sph(nv); rng=np.random.default_rng(0); V=V[rng.permutation(nv)]
    for v in V:
        a,c=lp_value(X,v); vals.append(a);cr.append(c); old.append(old_value(X,v))
        if time.time()-t0>tl: break
    vals=np.array(vals)
    print(f"{name}: L={l:.2f} nv={len(vals)} meanLP={vals.mean():.3f} minLP={vals.min()} LP/L={vals.mean()/l:.4f} (const {l/vals.mean():.3f}) old/L={np.mean(old)/l:.4f} cross={np.mean(cr):.1f}",flush=True)
run("circle",[torus(1,1,1,0,200)],tl=5)
ex={}
for p,q,N in [(2,3,120),(3,4,180),(2,7,180),(2,15,300)]:
    l,X,rr=best_torus(p,q,N)
    ex[(p,q)]=X; pickle.dump(ex,open('ex.pkl','wb'))
    run(f"T({p},{q}) r/R={rr:.2f}",X)
