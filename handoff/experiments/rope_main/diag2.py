# relaxed problem: only |X(s)-Y(s+t)|>=2 for a few shifts t (same or reversed direction handled by free orientation)
import gap as G,gapang as Q,numpy as np
from scipy.optimize import minimize
from multiprocessing import Pool
from math import pi
def ev(x,l,n,mode):
    A=G.curve(x[:n],l);B=G.curve(x[n:2*n],l)@G.rot(x[2*n:2*n+3]).T+x[2*n+3:]
    tr=lambda c:(c[1:]+c[:-1]).mean(0)/2
    d=tr(B)-tr(A);g=np.linalg.norm(d);v=d/(g+1e-9);a=(A[-1]-A[0])/l;b=(B[-1]-B[0])/l
    a=a-(a@v)*v;b=b-(b@v)*v;c=min(1,max(-1,(a@b)/(np.linalg.norm(a)*np.linalg.norm(b)+1e-9)))
    ang=np.arccos(abs(c));m=len(A);S=[0] if mode==0 else [0,m//8,-(m//8),m//4,-(m//4)]
    B2=B if c>=0 else B[::-1]          # pair so that the projected strands run the same way
    D=[np.linalg.norm(A[max(0,-t):m-max(0,t)]-B2[max(0,t):m-max(0,-t)],axis=1) for t in S]
    if mode==2:D+= [np.linalg.norm(A-B2[::-1],axis=1)]
    return (1-ang/pi)/(g+1e-3),np.concatenate(D),g,ang
def run(a):
    l,mode,seed=a;rng=np.random.default_rng(seed);n=6
    x=np.r_[rng.normal(size=2*n)*1.2,rng.normal(size=3)*(.2 if seed%2 else 1.5),rng.normal(size=3)*2]
    for w in(2,50,1500):
        x=minimize(lambda y:(lambda r:-r[0]+w*(np.maximum(2-r[1],0)**2).mean())(ev(y,l,n,mode)),x,method='L-BFGS-B',options={'maxiter':35,'maxfun':1200}).x
    r=ev(x,l,n,mode);return l,mode,r[0]*r[1].min()/2,r[1].min(),r[2],r[3]
if __name__=='__main__':
    l=3.1
    with Pool(3) as p:
        R=[]
        for r in p.imap_unordered(run,[(l,m,s) for s in range(7) for m in(0,1,2)],chunksize=1):
            R.append(r);print(['matching','+shifts','+shifts+rev'][r[1]],'lam %.3f dmin %.3f gap %.3f beta %.2f'%r[2:],flush=True)
