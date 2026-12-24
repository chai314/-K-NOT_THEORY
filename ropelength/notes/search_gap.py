# least distance of the means of two windows (length l, curvature<=1) whose points are all >=2 apart
import numpy as np
from math import pi,sin,sqrt
from scipy.optimize import minimize
from multiprocessing import Pool
def half(u,h0):
    w=u.reshape(-1,2);n=np.linalg.norm(w,axis=1);w=w/np.maximum(n,1)[:,None];K=6;h=h0/len(w)/K;F=np.eye(3);T=[]
    for a,b in w:
        k=np.hypot(a,b)
        if k<1e-12:T+=[F[0]]*K;continue
        nv=(a*F[1]+b*F[2])/k;ax=np.cross(F[0],nv);th=(np.arange(K)+.5)*h*k
        T.extend(np.cos(th)[:,None]*F[0]+np.sin(th)[:,None]*nv);c,s=np.cos(k*h*K),np.sin(k*h*K);F=F*c+np.cross(ax,F)*s+np.outer(F@ax,ax)*(1-c)
    return np.array(T)*h
def curve(u,l):
    N=len(u)//4;f=half(u[:2*N],l/2);v=u[2*N:].reshape(-1,2);b=half((-v*0+v).ravel(),l/2);b=b*np.array([-1,1,1])
    a=np.cumsum(f,0);c=np.cumsum(b,0);return np.vstack([c[::-1],np.zeros((1,3)),a])
def rot(e):
    a=np.linalg.norm(e)
    if a<1e-12:return np.eye(3)
    k=e/a;K=np.array([[0,-k[2],k[1]],[k[2],0,-k[0]],[-k[1],k[0],0]]);return np.eye(3)+np.sin(a)*K+(1-np.cos(a))*K@K
def ev(x,l,n):
    A=curve(x[:n],l);B=curve(x[n:2*n],l)@rot(x[2*n:2*n+3]).T+x[2*n+3:]
    tr=lambda c:(c[1:]+c[:-1]).mean(0)/2
    D=np.sqrt(((A[:,None]-B[None])**2).sum(2));return np.linalg.norm(tr(A)-tr(B)),np.maximum(2-D,0),D.min()
def run(a):
    l,seed=a;rng=np.random.default_rng(seed);n=12
    x=np.r_[rng.normal(size=2*n)*1.2,rng.normal(size=3)*1.5,rng.normal(size=3)*2]
    if seed==0:x=np.r_[np.tile([1.,0],n),pi/2,0,0,0,2.,0]
    if seed==1:x=np.r_[np.tile([1.,0],n//2),np.tile([-1.,0],n//2),pi/2,0,0,0,2.,0]
    for w in(2,50,2000):
        f=lambda y:(lambda r:r[0]+w*(r[1]**2).mean())(ev(y,l,n))
        x=minimize(f,x,method='L-BFGS-B',options={'maxiter':60,'maxfun':4500}).x
    r=ev(x,l,n);return l,r[0]+0,r[2]
if __name__=='__main__':
    ls=(2.8,3.2,3.6)
    with Pool(3) as p:R=p.map(run,[(l,s) for l in ls for s in range(9)],chunksize=1)
    for l in ls:
        q=sorted((r[1]/r[2]*2,r[1],r[2]) for r in R if r[0]==l and r[2]>1.9);s=sin(l/2)/(l/2)
        print('l',l,'min gap (rescaled) ',[round(a[0],3) for a in q[:4]],'| lemma %.3f'%sqrt(max(4-l*l/6,0)),'circle variance %.3f'%sqrt(4-2*(1-s*s)),'needed >1.571')
