import abovepi as A  # same directory,numpy as np
from math import pi
from multiprocessing import Pool
from scipy.optimize import minimize
def run(a):
    l,lam,P,N,seed=a;rng=np.random.default_rng(100+seed)
    if seed==0:u=np.tile([1.,.05],N)
    elif seed==1:u=np.r_[np.tile([1.,0.],N-N//3),np.tile([-1.,.3],N//3)]
    else:u=rng.normal(size=2*N)*1.2
    for w in(3,60):
        def f(u):
            c,p,_=A.ev(u,P,l,lam);return -(c-w*p)
        u=minimize(f,u,method='Powell',options={'maxfev':500}).x
    return (*A.ev(u,P,l,lam),P,l,lam)
if __name__=='__main__':
    S=((3.0,1/1.665),(3.2,1/1.62))
    J=[(l,lam,P,N,k) for l,lam in S for P,N in((5.2,6),(5.9,6),(7.5,8),(9.,8),(11.,9)) for k in range(3)]
    J.sort(key=lambda j:-j[2]*j[3])
    with Pool(4) as p:R=p.map(run,J,chunksize=1)
    for l,lam in S:
        q=sorted((r for r in R if r[4]==l and r[2]>1.97),reverse=True)
        print('l',l,'lam %.4f straight %.4f limit .3183 | feasible %d'%(lam,lam/2,len(q)),'| worst:',[('%.4f'%r[0],'d%.3f'%r[2],'P%.1f'%r[3]) for r in q[:5]])
