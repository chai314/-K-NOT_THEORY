import abovepi as A  # same directory,numpy as np
from math import pi,sqrt
from multiprocessing import Pool
from scipy.optimize import minimize
# helix with curvature 1, torsion t: Bishop curvature vector turns at rate t
def hel(N,P,r): 
    t=sqrt(r-r*r)/r; a=(np.arange(N)+.5)*P/N*t; return np.c_[np.cos(a),np.sin(a)].ravel()
def run(a):
    l,lam,P,N,seed=a;rng=np.random.default_rng(700+seed)
    if seed==0:u=hel(N,P,.862)
    elif seed==1:u=hel(N,P,.862)+rng.normal(size=2*N)*.3
    elif seed==2:u=np.tile([1.,.05],N)
    else:u=rng.normal(size=2*N)*1.2
    for w in(3,60):
        def f(u):
            c,p,_=A.ev(u,P,l,lam);return -(c-w*p)
        u=minimize(f,u,method='Powell',options={'maxfev':420}).x
    return (*A.ev(u,P,l,lam),P,l,lam,seed)
if __name__=='__main__':
    S=((3.1,.512),(3.4,.516),(3.8,.52))
    J=[(l,lam,P,N,k) for l,lam in S for P,N in((3.,5),(5.9,7),(8.,8),(11.,9)) for k in range(4)]
    J.sort(key=lambda j:-j[2]*j[3])
    with Pool(4) as p:R=p.map(run,J,chunksize=1)
    for l,lam in S:
        q=sorted((r for r in R if r[4]==l and r[2]>1.97),reverse=True)
        print('l',l,'lam %.3f straight %.4f limit .3183 | feasible %d'%(lam,lam/2,len(q)),'| worst:',[('%.4f'%r[0],'d%.3f'%r[2],'P%.1f'%r[3],r[6]) for r in q[:4]])
