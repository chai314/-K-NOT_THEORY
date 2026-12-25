# repair term: crude volume bound vs LP over radial weights W(|p-x|) tested on the normal discs
import numpy as np
from scipy.optimize import linprog
from scipy.integrate import quad
pi=np.pi
def c(l): return 1/pi+pi*l*l/16+pi**3*(2*l)**4/16384+0.29*pi**5*(2*l)**6/131072
def crude(l):   # M<=pi(1-d)^2/4, N(r)<=4/3((r+1)^3-1)
    g=lambda r:(1-l*r)**2/(16*r*r)
    return g(2)*104/3+quad(lambda r:g(r)*4*(r+1)**2,2,1/l)[0]
U=np.linspace(0,.5,20001)
def M(d): return max(0,(np.sin(pi*U)*(1-U-d)).max())
ns,na=40,96
s=np.sqrt((np.arange(ns)+.5)/ns); al=(np.arange(na)+.5)/na*2*pi
S,A=np.meshgrid(s,al,indexing='ij'); S=S.ravel(); SA=S*np.sin(A.ravel()); dA=pi/len(S)
def disc(edges,rho,psi):
    t=np.sqrt(rho*rho+S*S+2*rho*SA*np.sin(psi))
    j=np.searchsorted(edges,t)-1; n=len(edges)-1; ok=(j>=0)&(j<n)
    return (np.bincount(j[ok],minlength=n)*dA, np.bincount(j[ok],weights=SA[ok],minlength=n)*dA)
def lp(l,nb=50,nr=65,npsi=50):
    R=1/l; edges=np.linspace(1,R+1,nb+1); rows=[];rhs=[]
    for rho in np.linspace(2,R,nr)[:-1]:
        G=M(l*rho)/(4*pi*rho*rho)
        for psi in np.linspace(.05,pi/2,npsi):
            a,b=disc(edges,rho,psi)
            for row in (a-b,a+b): rows.append(-row); rhs.append(-G*np.sin(psi)*1.02)
    vol=4*pi/3*np.diff(edges**3)
    sc=1/max(-min(rhs),1e-12)
    r=linprog(vol,A_ub=np.array(rows),b_ub=np.array(rhs)*sc,bounds=(0,None))
    W=r.x/sc
    # check on a finer, shifted grid of (rho,psi)
    worst=1
    for rho in np.linspace(2,R,97)[:-1]:
        G=M(l*rho)/(4*pi*rho*rho)
        for psi in np.linspace(.02,pi/2,83):
            a,b=disc(edges,rho,psi)
            if G>0: worst=min(worst,min((a-b)@W,(a+b)@W)/(G*np.sin(psi)))
    return vol@W, worst
for l in (.435,.445,.455):
    v,w=lp(l); B=v/w
    print(f"l={l} main={c(l):.5f} crude={crude(l):.5f} 1/(main+crude)={1/(c(l)+crude(l)):.4f} | LP={v:.5f} worst={w:.3f} rep={B:.5f} 1/(main+rep)={1/(c(l)+B):.4f}",flush=True)
