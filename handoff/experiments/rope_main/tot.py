import numpy as np
from math import pi,sin,cos,sqrt
from scipy.optimize import brentq
from abovepi import C
def F(s,l):
    r=sin(l/2)/(l/2);m=max(s+l-pi,0);return r*r*sin(s)-(m**3/6-m+sin(m))/l**2
def tot(l,lam):
    r=sin(l/2)/(l/2);g2=4-l*l/6
    b1=lambda s:2*r*np.sin(s/2);b2=lambda s:np.sqrt(g2-2/l**2*((l+pi-s)**2-2+2*np.cos(l+pi-s)))
    best=None
    for ss in np.arange(2.0,3.0,.02):
        if F(ss,l)<=0 or r*ss*ss/4>=min(b1(ss),b2(pi)):continue
        f=lambda b:np.maximum(1/b-lam,0)**2
        a=np.linspace(ss,pi,1500);c=np.linspace(pi,pi+l,3000)
        i1=np.trapezoid(f(b1(a)),a)/8;i2=np.trapezoid(f(b2(c)),c)/8
        if best is None or i1+i2<best[0]:best=(i1+i2,ss,i1,i2)
    if best is None:return None
    phi=np.linspace(0,l,300);X=1-(phi-2*np.sin(phi/2))/l;Y=2*np.sin(phi/2)/l
    w=max(C(lam*X,Y/X).max(),float(C(np.array([lam*r]),np.array([1.]))[0]))
    return w,best
for l,lams in((2.6,(.56,.57,.62)),(2.8,(.56,.574,.6,.6439)),(3.0,(.53,.56,.574,.59,.61))):
    for lam in lams:
        t=tot(l,lam)
        if t:print('l',l,'lam',lam,'window %.4f repair %.4f (sigma*=%.2f; <pi %.4f, >pi %.4f) constant %.4f'%(t[0],t[1][0],*t[1][1:],1/(t[0]+t[1][0])))
        else:print('l',l,'no admissible sigma*')
