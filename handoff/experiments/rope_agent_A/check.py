import numpy as np
from scipy.optimize import minimize
pi=np.pi; rng=np.random.default_rng(1)
# 1. the weaker crossing rule: H=theta+ceil(c+k-theta)
bad=0
for _ in range(200000):
    t1,t2=rng.uniform(-5,5,2); d=(t1-t2)%1; c=rng.random(); k2=rng.uniform(-3,3)
    H=lambda k,t,sg: sg*t+np.ceil(c+k-sg*t)
    for sg,need in ((1,d),(-1,1-d)):
        bad+=H(k2+need+1e-9,t1,sg)<=H(k2,t2,sg)
print("violations of weak crossing rule",bad)
# 2. mean cost with psi_R,psi_L functions of a=<T,v>
na,nb=1500,1440
a=np.sin((np.arange(na)+.5)/na*pi-pi/2); b=(np.arange(nb)+.5)/nb*2*pi
A,B=np.meshgrid(a,b,indexing='ij'); q=np.sqrt(1-A*A); W=q*pi/2   # measure da/2 with a=sin t
def mean(k,dR,dL,mu=.5):
    th=k*np.cos(B)/(pi*q); da=k*q*np.sin(B)
    return ((np.abs(mu*A+dR*da-th)+np.abs(mu*A+dL*da+th))*W).mean()/2
z=0*A; c0=mean(1,z,z); print("c0",c0,"1/c0",1/c0)
worst=1
for t in range(60):
    cR,cL=rng.normal(size=(2,6))*rng.choice([.01,.1,.5,2])
    f=lambda c:sum(j*c[j]*A**(j-1) for j in range(1,6))
    for k in (1,rng.random()):
        worst=min(worst,mean(k,f(cR),f(cL))-mean(k,z,z))
print("min(cost_psi - cost_0), random psi:",worst)
# 3. one-strand gap: minimum height of a planar arc of length pi that returns to the vertical
def g_num(phi,l=pi,n=80):
    d=l/n; best=9
    for t in range(8):
        al=lambda w:phi+np.cumsum(w)*d-w*d/2
        r=minimize(lambda w:np.cos(al(w)).sum()*d,rng.uniform(-1,1,n),bounds=[(-1,1)]*n,method='SLSQP',
          constraints={'type':'eq','fun':lambda w:np.sin(al(w)).sum()*d},options={'maxiter':200})
        if abs(np.sin(al(r.x)).sum()*d)<1e-6 and r.fun>0: best=min(best,r.fun)
    return best
for phi in [0,.5,1.0,pi/2]:
    print(f"phi={phi:.2f} far bound={-np.sin(phi)+np.sqrt(np.sin(phi)**2+8):.3f} arc of length pi: h_min={g_num(phi):.3f}")
