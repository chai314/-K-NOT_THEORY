# needed: lam*gap >= max(delta,1-delta)=1-beta/pi, beta=angle of the projected tangents of the averaged strands along v=(q-p)/|q-p|
# so lam_needed = max (1-beta/pi)/gap over admissible window pairs
import search_gap as G,numpy as np
from math import pi,sin,sqrt
from scipy.optimize import minimize
from multiprocessing import Pool
def full(x,l,n):
    A=G.curve(x[:n],l);B=G.curve(x[n:2*n],l)@G.rot(x[2*n:2*n+3]).T+x[2*n+3:]
    tr=lambda c:(c[1:]+c[:-1]).mean(0)/2
    d=tr(B)-tr(A);g=np.linalg.norm(d);v=d/(g+1e-9);a=(A[-1]-A[0])/l;b=(B[-1]-B[0])/l
    a=a-(a@v)*v;b=b-(b@v)*v;c=min(1,abs(a@b)/(np.linalg.norm(a)*np.linalg.norm(b)+1e-9))
    D=np.sqrt(((A[:,None]-B[None])**2).sum(2));return (1-np.arccos(c)/pi)/g,np.maximum(2-D,0),D.min(),g,np.arccos(c)
def run(a):
    l,seed=a;rng=np.random.default_rng(seed);n=8
    x=np.r_[rng.normal(size=2*n)*1.2,rng.normal(size=3)*(0.2 if seed%2 else 1.5),rng.normal(size=3)*2]
    if seed==0:x=np.r_[np.tile([1.,0],n),pi/2,0,0,0,2.,0]
    if seed==1:x=np.r_[np.tile([1.,0],n),0.3,0,0,0,2.2,0.3]
    for w in(2,50,1500):
        x=minimize(lambda y:(lambda r:-r[0]+w*(r[1]**2).mean())(full(y,l,n)),x,method='L-BFGS-B',options={'maxiter':60,'maxfun':3500}).x
    r=full(x,l,n);return l,r[0]*r[2]/2,r[2],r[3],r[4]
def Hc(l,lam):  # coils of curvature 1: worst cost over admissible pitch
    from abovepi import C
    best=(0,)
    for r in np.linspace(.5,.999,500):
        c=sqrt(r-r*r);w=1/sqrt(r);u=np.linspace(pi,3*pi,400)
        if (4*r*r*np.sin(w*u/2)**2+(c*w*u)**2).min()<4:continue
        R=r*sin(w*l/2)/(w*l/2);sp=w*sqrt(R*R+c*c);q=w*R/sqrt(R*R+c*c)
        best=max(best,(float(C(np.array([lam*sp]),np.array([q]))[0]),r))
    return best
if __name__=='__main__':
    ls=(3.0,3.4,3.8,4.2)
    with Pool(4) as p:R=p.map(run,[(l,s) for l in ls for s in range(12)],chunksize=1)
    for l in ls:
        q=sorted((r for r in R if r[0]==l and r[2]>1.85),key=lambda r:-r[1])[:3];lam=q[0][1]
        print('l',l,'lam needed %.4f'%lam,'straight %.4f'%(lam/2),'coil %.4f (r=%.3f)'%Hc(l,lam),'limit .3183 | top:',[('lam %.3f'%r[1],'gap %.3f'%r[3],'angle %.2f'%r[4],'d%.2f'%r[2]) for r in q])
