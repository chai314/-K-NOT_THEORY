import numpy as np
from math import pi,sin,sqrt
exec(open('../rope_main/final.py').read().split("for l in(2.,")[0])
def Phi_tab(l,n=361,ns=200):
    a=np.linspace(-pi/2,pi/2,n); P1,P2=np.meshgrid(a,a,indexing='ij'); ok=abs(P2-P1)<=l+1e-12
    p1=P1[ok];p2=P2[ok]; s=(np.arange(ns)+.5)/ns*l
    hi=np.sin(np.minimum(np.minimum(p1[:,None]+s,p2[:,None]+l-s),pi/2)).mean(1)
    lo=np.sin(np.maximum(np.maximum(p1[:,None]-s,p2[:,None]-l+s),-pi/2)).mean(1)
    d=(np.sin(p2)-np.sin(p1))/l
    Y=np.linspace(0,1,401); return Y,np.array([d[(lo<=y+2e-3)&(hi>=y-2e-3)].max() for y in Y])
def width(l,sig):
    Y,P=Phi_tab(l); t=np.linspace(0,sig/2,2001);dt=t[1]-t[0]; y=0;h=0;out=[0]
    for _ in t[1:]:
        y1=y+dt*np.interp(y,Y,P); h+=dt*(y+y1)/2; y=y1; out.append(h)
    return lambda s:np.interp(s/2,t,out)
for l in (2.8,3.0,pi):
    r=sin(l/2)/(l/2);g=sqrt(4-l*l/6);lam=1/g
    s1=brentq(lambda x:Fz(x,l),1.5,5) if Fz(5,l)<0 else 5
    S=np.linspace(1.5,pi+l,1500);b=np.array([B(s,l) for s in S]);m=np.minimum.accumulate(b[::-1])[::-1]
    W=width(l,pi); h=W(S)
    ok=(S<=min(s1,pi))&(2*h<m); i=np.max(np.nonzero(ok)[0]); ss=S[i]
    def rep(i0,lm):
        f=np.maximum(1-lm*b[i0:],0)**2/b[i0:]**2/8; return np.sum((f[1:]+f[:-1])/2)*(S[1]-S[0])
    c=C(lam*r,1)
    print(f"l={l:.4f} s1={s1:.3f} sigma*={ss:.3f} h={h[i]:.3f} (old {r*ss*ss/8:.3f}, circle {r*(1-np.cos(ss/2)):.3f}) m={m[i]:.3f} circle={c:.5f} repair={rep(i,lam):.5f} const={1/(c+rep(i,lam)):.4f}",flush=True)
