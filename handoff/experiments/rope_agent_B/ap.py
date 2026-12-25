import numpy as np
from math import pi,sin,sqrt
from scipy.integrate import quad
def Phi(g): return sqrt(1-g*g)+g*np.arcsin(g) if g<1 else g*pi/2
def C(x,q): # x = lam*|p'|
    if q<1e-9: return x/2
    return 2*q/pi**2*quad(lambda t:Phi(x*pi/(2*q)*np.sin(2*t)),0,pi/2)[0]
l=3.0; r=sin(l/2)/(l/2)
def F(f,lam):
    X=1-(f-2*sin(f/2))/l; y=2*sin(f/2)/l
    return max(C(lam*x,y/x) for x in (r,X))
def helix(rr,lam,u):
    h=sqrt(rr-rr*rr); c=sqrt(rr); w=1/c   # T=(-a sin ws, a cos ws, b), a=rr/c, b=h/c
    a=rr/c; b=h/c; sc=sin(w*l/2)/(w*l/2)
    m=sqrt((a*sc)**2+b*b); n=a*sc*w   # |p''|
    q=n/m * 1.0   # p'' normal to p'
    s=np.linspace(pi,3*pi,4000); ch=np.sqrt((2*rr*np.sin(s/(2*c)))**2+(h*s/c)**2).min()
    cos=a*a*np.cos(w*l)+b*b
    return C(lam*m,q), np.arccos(cos), ch
for lam in [.6006,.62]:
    print("lam",lam,[(f,round(F(f,lam),4)) for f in [0,.5,1,1.5,2,2.25,2.5,2.75,3]])
    best=max((helix(rr,lam,0)+(rr,) for rr in np.linspace(.02,.999,1000) if helix(rr,lam,0)[2]>=1.999),key=lambda z:z[0]); print("worst helix cost,phi,chord,r",best)
    bp=max((helix(rr,lam,0)+(rr,) for rr in np.linspace(.02,.999,1000) if helix(rr,lam,0)[2]>=1.999),key=lambda z:z[1]); print("max-phi helix",bp, "F(phi)",F(bp[1],lam))
