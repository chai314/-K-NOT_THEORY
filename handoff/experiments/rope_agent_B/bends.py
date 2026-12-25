import numpy as np, time
from scipy.optimize import minimize
from scipy.spatial.transform import Rotation as R
t=np.linspace(0,np.pi,61); A=np.stack([np.cos(t),np.sin(t),0*t],1); d=np.linspace(-1,1,61); DA=np.stack([d,0*d,0*d],1)
def B(x): 
    r=R.from_rotvec(x[:3]); return r.apply(A)+x[3:], r.apply(DA)+x[3:]
def md(P,Q): return np.linalg.norm(P[:,None]-Q[None],axis=2)
def obj(x): 
    b,db=B(x); m=md(DA,db).ravel(); k=m.min(); return k-np.log(np.exp(-60*(m-k)).sum())/60
def con(x):
    b,_=B(x); m=md(A,b).ravel(); k=np.sort(m)[:25]; return k-2
rng=np.random.default_rng(0); best=9; t0=time.time(); n=0
while time.time()-t0<45:
    x0=np.r_[R.random(random_state=rng).as_rotvec(), rng.uniform(-2.5,2.5,3)]
    r=minimize(obj,x0,constraints={'type':'ineq','fun':con},method='SLSQP',options={'maxiter':60}); n+=1
    b,db=B(r.x)
    if md(A,b).min()>=1.999:
        g=md(DA,db).min()
        if g<best: best=g; bx=r.x; print(n,"chord gap",g,flush=True)
print("best",best,bx, n)
