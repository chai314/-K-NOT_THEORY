import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
def Phi(x): return np.sqrt(1-x*x)+x*np.arcsin(x) if x<1 else x*np.pi/2
def c(k):
    if k==0: return .25
    return 2*k/np.pi**2*quad(lambda t:Phi(np.pi/4*np.sin(2*t)/k),0,np.pi/2,limit=200)[0]
for k in [0,.25,.5,.75,1]: print(k,c(k),1/c(k))
print("k*",brentq(lambda k:c(k)-1/np.pi,.3,1),"slope",c(1)-.25,"TC/L threshold",(1/np.pi-.25)/(c(1)-.25))
S=2*np.sqrt(3); x=np.linspace(-S,3*S,8001)
def z(x):
    y=np.mod(x+S/2,S)-S/2; n=np.floor((x+S/2)/S); d=np.abs(y)
    a=np.where(d<=S/2,np.sqrt(np.maximum(4-d*d,0))-1,0)
    return a*(-1)**n
s=x[(x>=0)&(x<2*S)][::4]
P=np.stack([s,0*s,z(s)],1)
def md(Q): return min(np.linalg.norm(Q-p,axis=1).min() for p in P)
for i in (0,1): print("perp",i,md(np.stack([i*S+0*x,x,-(-1)**i*z(x)],1)))
print("parallel",md(np.stack([x,S+0*x,-z(x)],1)),"len/half period",np.hypot(np.diff(z(np.linspace(0,S,20001))),S/20000).sum())
