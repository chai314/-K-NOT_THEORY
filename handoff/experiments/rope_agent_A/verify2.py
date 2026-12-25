# Weight W = sum_j w_j 1[e_j<=|p-x|<e_{j+1}].  Claim for all rho in [2,1/lam], sigma=sin(psi) in [0,1]:
#   int_D W dA - |int_D W u dA| >= g(rho)*sigma,  g(rho)=(1-lam*rho)^2/(16 rho^2),
#   D = unit disc (u,y), |p-x|^2 = rho^2+u^2+y^2+2*rho*sigma*u.
# Then repair <= int W dV = sum w_j 4pi/3 (e_{j+1}^3-e_j^3).
import numpy as np
from math import pi
from scipy.optimize import linprog
import sys
lam=float(sys.argv[1]); R=1/lam
E=np.round(np.arange(1.6,2.4001,.05),3)
NU=3000
th=np.linspace(-pi/2,pi/2,NU+1); U=np.sin(th); u0=U[:-1]; u1=U[1:]; du=u1-u0   # fine strips near the rim
Ymin=np.sqrt(np.maximum(0,1-np.maximum(u0**2,u1**2))); Ymax=np.where((u0<=0)&(u1>=0),1.,np.sqrt(np.maximum(0,1-np.minimum(u0**2,u1**2))))
u2min=np.where((u0<=0)&(u1>=0),0,np.minimum(u0**2,u1**2)); u2max=np.maximum(u0**2,u1**2)
rt=lambda z:np.sqrt(np.maximum(z,0))
def strips(r0,r1,s0,s1):
    pr=[a*b for a in (r0,r1) for b in (s0,s1)]; lo,hi=min(pr),max(pr)
    Qmin=r0*r0+u2min+2*np.minimum(lo*u0,hi*u0); Qmax=r1*r1+u2max+2*np.maximum(lo*u1,hi*u1)
    Lin=[];Lout=[]
    for a,b in zip(E[:-1],E[1:]):
        Lin.append(2*np.maximum(0,np.minimum(rt(b*b-Qmax),Ymin)-rt(a*a-Qmin)))
        Lout.append(2*np.where(b*b>=Qmin,np.maximum(0,np.minimum(rt(b*b-Qmin),Ymax)-rt(a*a-Qmax)),0))
    return np.array(Lin),np.array(Lout)
def lhs(w,r0,r1,s0,s1):
    # int W (1 -+ u) dA, both integrands >= 0
    li=w@strips(r0,r1,s0,s1)[0]
    return min((li*du*(1-u1)).sum(),(li*du*(1+u0)).sum())
g=lambda r:(1-lam*r)**2/(16*r*r)
vol=4*pi/3*np.diff(E**3); n=len(vol)
# LP on point constraints
S=g(2.0); rows=[];rhs=[]
for rho in np.linspace(2,R,90)[:-1]:
    for sig in np.linspace(.02,1,80):
        Li,_=strips(rho,rho,sig,sig); A=Li@du; Mo=Li@(du*(u0+u1)/2)
        for s in (1,-1): rows.append(-(A-s*Mo)); rhs.append(-g(rho)*sig*1.004/S)
rr=np.linspace(1,2,21); nz=len(rr)-1
rows=[np.concatenate([r,np.zeros(nz)]) for r in rows]
for i in range(nz):
    for sig in np.linspace(0,.995,30):
        Li,_=strips(rr[i],rr[i+1],sig,sig); A=Li@(du*(1-u1)); C=Li@(du*(1+u0))
        for V in (A,C):
            row=np.zeros(n+nz); row[:n]=-V/np.sqrt(1-sig*sig); row[n+i]=1; rows.append(row); rhs.append(0)
res=linprog(np.concatenate([vol,-2*np.diff(rr)]),A_ub=rows,b_ub=rhs,bounds=(0,None)); w=res.x[:n]*S
w=np.where(w<1e-9,0,w)
B=vol@w; print('LP B',B,flush=True); w=w*1.0; B=1.012*B
print("weights",{f"[{E[j]},{E[j+1]}]":float(f'{w[j]:.4g}') for j in range(n) if w[j]>0},"B",B)
# rigorous check by branch and bound
import time; t0=time.time()
stack=[(r,r+(R-2)/4,s,s+.125) for r in np.linspace(2,R,5)[:-1] for s in np.arange(0,1,.125)]
done=0; fail=None; minslack=9
while stack:
    r0,r1,s0,s1=stack.pop()
    need=g(r0)*s1
    have=lhs(w,r0,r1,s0,s1)
    if 1.012*have>=need: done+=1; continue
    if time.time()-t0>45: fail=("timeout",r0,r1,s0,s1,have,need,len(stack),done); break
    if (r1-r0)<5e-5 and (s1-s0)<3e-4: fail=("box",r0,r1,s0,s1,have,need); break
    rm=(r0+r1)/2; sm=(s0+s1)/2
    if (r1-r0)*4>(s1-s0): stack+= [(r0,rm,s0,s1),(rm,r1,s0,s1)]
    else: stack+=[(r0,r1,s0,sm),(r0,r1,sm,s1)]
print("verified" if fail is None else fail, "boxes",done,"time",time.time()-t0)
own=0; r2=np.linspace(1,2,101); ss=np.concatenate([np.linspace(0,.95,96),np.linspace(.95,1,26)[1:]])
for a,b in zip(r2[:-1],r2[1:]):
    own+=2*(b-a)*min(lhs(w,a,b,p,q)/np.sqrt(1-p*p) for p,q in zip(ss[:-1],ss[1:]))
own*=1.012; B=B-own
print("own",own,"B-own",B)
main=1/pi+pi*lam**2/16+pi**3*(2*lam)**4/16384+0.29*pi**5*(2*lam)**6/131072
print("main",main,"total",main+B,"constant",1/(main+B))
