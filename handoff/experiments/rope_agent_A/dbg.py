# Certificate for repair(lam) <= int W dV - own.  usage: python3 proof275.py lam
import sys, time, numpy as np
from math import pi
from scipy.optimize import linprog
from scipy.integrate import quad
exec(open('verify2.py').read().split('def lhs')[0].replace("lam=float(sys.argv[1])","lam=float(sys.argv[1])") .split('# LP')[0])
g=lambda r:(1-lam*r)**2/(16*r*r)
def two(w,r0,r1,s0,s1):
    li=w@strips(r0,r1,s0,s1)[0]; return min((li*du*(1-u1)).sum(),(li*du*(1+u0)).sum())
def rowsAt(r0,r1,s0,s1):
    Li=strips(r0,r1,s0,s1)[0]; return Li@(du*(1-u1)), Li@(du*(1+u0))
vol=4*pi/3*np.diff(E**3); n=len(vol); S=g(2.0)
rr=np.linspace(1,2,21); nz=len(rr)-1
rows=[];rhs=[]
def add(rho,sig):
    for V in rowsAt(rho,rho,sig,sig):
        t=g(rho)*sig*1.0006/S
        if t>1e-9: rows.append(np.concatenate([-V/t,np.zeros(nz)])); rhs.append(-1.)
for rho in np.linspace(2,R,70)[:-1]:
    for sig in np.linspace(.02,1,60): add(rho,sig)
for i in range(nz):
    for sig in np.linspace(0,.995,30):
        for V in rowsAt(rr[i],rr[i+1],sig,sig):
            row=np.zeros(n+nz); row[:n]=-V/np.sqrt(1-sig*sig); row[n+i]=1; rows.append(row); rhs.append(0)
t0=time.time(); ok=False
for it in range(2):
    res=linprog(np.concatenate([vol,-2*np.diff(rr)]),A_ub=np.array(rows),b_ub=np.array(rhs),bounds=(0,None))
    w=res.x[:n]*S
    stack=[(r,r+(R-2)/4,s,s+.125) for r in np.linspace(2,R,5)[:-1] for s in np.arange(0,1,.125)]
    bad=[];boxes=0
    while stack and len(bad)<25:
        r0,r1,s0,s1=stack.pop(); need=g(r0)*s1; have=two(w,r0,r1,s0,s1)
        if have>=need: boxes+=1; continue
        pr=two(w,(r0+r1)/2,(r0+r1)/2,(s0+s1)/2,(s0+s1)/2)
        pn=g((r0+r1)/2)*(s0+s1)/2
        if pr<pn*1.0002 or (r1-r0<3e-5 and s1-s0<2e-4): bad.append(((r0+r1)/2,(s0+s1)/2)); continue
        rm=(r0+r1)/2; sm=(s0+s1)/2
        if (r1-r0)*4>(s1-s0): stack+=[(r0,rm,s0,s1),(rm,r1,s0,s1)]
        else: stack+=[(r0,r1,s0,sm),(r0,r1,sm,s1)]
    print("iter",it,"volB",vol@w,"bad",len(bad),"boxes",boxes,f"{time.time()-t0:.0f}s",flush=True)
    if not bad: ok=True; break
    if time.time()-t0>80: break
    for r,s in bad[:3]:
        V=rowsAt(r,r,s,s); print("bad",r,s,"have",[v@w for v in V],"need",g(r)*s,"two",two(w,r,r,s,s), "tn",g(r)*s*1.0006/S)
    for r,s in bad: add(r,s)
own=0; r2=np.linspace(1,2,101); ss=np.concatenate([np.linspace(0,.95,96),np.linspace(.95,1,26)[1:]])
for a,b in zip(r2[:-1],r2[1:]):
    own+=2*(b-a)*min(two(w,a,b,p,q)/np.sqrt(1-p*p) for p,q in zip(ss[:-1],ss[1:]))
B=vol@w-own
gg=lambda t:pi*lam*np.sin(t)*np.cos(t)
main=2/pi**2*quad(lambda t:np.sqrt(1-gg(t)**2)+gg(t)*np.arcsin(gg(t)),0,pi/2,epsabs=1e-13)[0]
print("verified",ok,"volume",vol@w,"own",own,"repair",B,"main",main,"total",main+B,"constant",1/(main+B))
print({f"[{E[j]},{E[j+1]}]":float(w[j]) for j in range(n) if w[j]>0})
