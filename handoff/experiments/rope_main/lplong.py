# upper bound for the mean cost: LP over (tau,D)=(|T+-T-|,|chord|) at one window l>pi, D>=2, and the spectrum nu(w) of T.
import numpy as np
from math import pi
from scipy.optimize import linprog
from abovepi import C
def lp(l,lam,full=False):
    tau=np.linspace(0,2,41);D=np.linspace(2,l,45);T,DD=np.meshgrid(tau,D);T=T.ravel();DD=DD.ravel()
    cost=C(lam*DD/l,T/DD)
    w=np.r_[np.linspace(0,3,301),np.linspace(3.1,40,120)];w[0]=1e-6
    nm,nw=len(T),len(w);S=4*np.sin(w*l/2)**2
    c=np.r_[-cost,np.zeros(nw)]
    Ae=[np.r_[np.ones(nm),np.zeros(nw)],np.r_[np.zeros(nm),np.ones(nw)],np.r_[T**2,-S],np.r_[DD**2,-S/w**2]];be=[1,1,0,0]
    Au=[np.r_[np.zeros(nm),w**2]];bu=[1.]                                  # curvature<=1
    for u in np.arange(.2,3*pi,.1):
        m=min(u,pi);Au.append(np.r_[np.zeros(nm),-4*np.sin(w*u/2)**2/w**2]);bu.append(-4*np.sin(m/2)**2+1e-9)
        if u<=pi:Au.append(np.r_[np.zeros(nm),-np.cos(w*u)]);bu.append(-np.cos(u)+1e-9)
    r=linprog(c,A_ub=np.array(Au),b_ub=bu,A_eq=np.array(Ae),b_eq=be,method='highs')
    if r.status:return None,None
    x=r.x;i=[(round(T[j],2),round(DD[j],2),round(x[j],3)) for j in range(nm) if x[j]>.01];k=[(round(w[j],2),round(x[nm+j],3)) for j in range(nw) if x[nm+j]>.01]
    return -r.fun,(i,k)
if __name__=='__main__':
    print('limit',1/pi)
    for lam in(.52,.55):
        for l in(3.2,3.6,3.9,4.2,4.6):
            v,i=lp(l,lam);print('lam',lam,'l',l,'LP bound',None if v is None else round(v,4),i,flush=True)
