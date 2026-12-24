import numpy as np
from math import pi,sin,sqrt
from scipy.integrate import quad
from scipy.optimize import brentq
def Phi(g): return sqrt(1-g*g)+g*np.arcsin(g) if g<1 else g*pi/2
def C(x,q): # (2/pi) int int max(x sin t cos t, q cosb/pi) = (2q/pi^2) int Phi(pi x/(2q) sin2t) dt
    if q<1e-9: return x/2
    return 2*q/pi**2*quad(lambda t:Phi(pi*x/(2*q)*sin(2*t)),0,pi/2,limit=200,points=[pi/4])[0]
print('check',1/C(.5,1),C(.5,0))
def Fz(x,l):  # int_0^x E cos(min(|w+D|,pi)) dw, D triangular on [-l,l]
    D=np.linspace(-l,l,2001);w=(l-abs(D))/l**2;dd=D[1]-D[0]
    W=np.linspace(0,x,801);v=np.array([np.sum(w*np.cos(np.minimum(abs(y+D),pi)))*dd for y in W])
    return np.sum((v[1:]+v[:-1])/2)*(W[1]-W[0])
def B(s,l):
    r=sin(l/2)/(l/2);a=2*sin(s/2)*r if s<=pi else 0
    D=np.linspace(-l,l,4001);w=(l-abs(D))/l**2;dd=D[1]-D[0]
    u=np.clip(s-abs(D),0,pi);v=np.sum(w*4*np.sin(u/2)**2)*dd-l*l/6
    return max(a,sqrt(max(v,0)))
for l in(2.,2.5,2.8,3.):
    r=sin(l/2)/(l/2);g=sqrt(4-l*l/6);lam=1/g
    s1=brentq(lambda x:Fz(x,l),1.5,5) if Fz(5,l)<0 else 5
    S=np.linspace(1.5,pi+l,1500);b=np.array([B(s,l) for s in S]);m=np.minimum.accumulate(b[::-1])[::-1]
    ok=(S<=min(s1,pi))&(2*r*S**2/8<m);i=np.max(np.nonzero(ok)[0]);ss=S[i]
    f=np.maximum(1-lam*b[i:],0)**2/b[i:]**2/8;rep=np.sum((f[1:]+f[:-1])/2)*(S[1]-S[0])
    ph=np.linspace(0,l,201);x=1-(ph-2*np.sin(ph/2))/l;c=[C(lam*X,2*sin(p/2)/(l*X)) for X,p in zip(x,ph)]
    k=int(np.argmax(c));tot=max(c)+rep
    print(f'l {l} sigma1 {s1:.3f} sigma* {ss:.3f} 2h {2*r*ss**2/8:.3f} m {m[i]:.3f} min lam*B {lam*b[i:].min():.3f} | circle {C(lam*r,1):.5f} max-phi at {ph[k]:.2f} {max(c):.5f} repair {rep:.5f} const {1/tot:.4f}')
