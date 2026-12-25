# majorised cost of the admissible helix r=.862 (a lower bound for the relaxation value), l=3.4, lam=.53
import numpy as np
from math import pi,sin,sqrt,cos
from scipy.optimize import linprog
exec(open('splp2.py').read().split('w=np.r_')[0])
l,lam=3.4,.53; Dmin=2*sin(l/2)
def F(t,D): return Cf(lam*D/l, np.maximum(t/D,1e-9))
def env(t0,D0,box):   # box=(tlo,thi,Dlo,Dhi); concave majorant in (tau^2,D^2) at (t0^2,D0^2)
    t=np.sqrt(np.linspace(box[0]**2,box[1]**2,121)); D=np.sqrt(np.linspace(box[2]**2,box[3]**2,121))
    T,DD=np.meshgrid(t,D); T,DD=T.ravel(),DD.ravel()
    ok=DD<=l-(2*np.arcsin(T/2)-T)+1e-9; T,DD=T[ok],DD[ok]
    T=np.r_[T,t0]; DD=np.r_[DD,D0]
    r=linprog(-F(T,DD),A_eq=np.array([np.ones(len(T)),T**2,DD**2]),b_eq=[1,t0**2,D0**2],bounds=(0,None),method='highs')
    return -r.fun
rr=.862; h=sqrt(rr-rr*rr); c=sqrt(rr); a=rr/c; b=h/c
t0=2*a*sin(l/(2*c)); D0=sqrt((2*rr*sin(l/(2*c)))**2+(b*l)**2)
print("helix tau",t0,"D",D0,"true cost",float(F(np.array([t0]),np.array([D0]))[0]))
def box(refs,s):
    lo,hi,Dl,Dh=0,2,Dmin,l
    for r in refs:
        d=abs(s-r); w=min(2*d, t0*d+d*d)
        lo=max(lo,t0-2*d); hi=min(hi,t0+2*d); Dl=max(Dl,D0-w); Dh=min(Dh,D0+w)
    return (lo,max(hi,lo+1e-6),Dl,max(Dh,Dl+1e-6))
for name,refs,shifts in [("one middle window, stretch pi",[0],np.linspace(-pi/2,pi/2,9)),
                        ("two windows 0 and pi/2, stretch pi",[0,pi/2],np.linspace(-pi/4,3*pi/4,9)),
                        ("two windows, stretch pi/2",[0,pi/2],np.linspace(0,pi/2,9))]:
    v=[env(t0,D0,box(refs,s)) for s in shifts]
    print(name,"mean majorised cost %.4f"%np.mean(v),np.round(v,4))
