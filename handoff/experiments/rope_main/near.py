# adversary: curvature<=1 space curve of length sig+l ; minimise |p(s+sig)-p(s)| and min over the arc of <p'(u),p(s+sig)-p(s)>
import numpy as np
from math import pi,sin
from scipy.optimize import minimize
from multiprocessing import Pool
def tang(u,L,N,sub):
    w=u.reshape(N,2);n=np.linalg.norm(w,axis=1);w=w/np.maximum(n,1)[:,None]
    F=np.eye(3);h=L/N/sub;T=[]
    for a,b in w:
        k=np.hypot(a,b)
        if k<1e-12: T+= [F[0]]*sub; continue
        nn=(a*F[1]+b*F[2])/k;ax=np.cross(F[0],nn);th=(np.arange(sub)+.5)*h*k
        T+=list(np.cos(th)[:,None]*F[0]+np.sin(th)[:,None]*nn)
        c,s=np.cos(k*h*sub),np.sin(k*h*sub);F=np.array([f*c+np.cross(ax,f)*s+ax*(ax@f)*(1-c) for f in F])
    return np.array(T)
def ev(u,l,sig,N=12,sub=10):
    L=sig+l;T=tang(u,L,N,sub);n=len(T);h=L/n
    g=np.vstack([np.zeros(3),np.cumsum(T,0)*h]);G=np.vstack([np.zeros(3),np.cumsum((g[1:]+g[:-1])/2,0)*h]);x=np.arange(n+1)*h
    I=lambda F,t:np.array([np.interp(t,x,F[:,i]) for i in range(3)])
    q=np.linspace(0,sig,25)
    d=(I(G,sig+l)-I(G,sig)-I(G,l))/l            # p(sig)-p(0)
    pr=np.array([(I(g,t+l)-I(g,t))/l for t in q])
    return np.linalg.norm(d),(pr@d).min()
def run(a):
    l,sig,mode,seed=a;rng=np.random.default_rng(seed);N=12
    f=lambda u:ev(u,l,sig)[mode]
    u0=np.tile([1.,0],N) if seed==0 else rng.normal(size=2*N)*(1 if seed%2 else .3)+np.tile([1.,0],N)
    r=minimize(f,u0,method='Powell',options={'maxfev':1500});return a,r.fun,r.x
if __name__=='__main__':
    J=[(l,s,m,k) for l,s in((2.8,2.0),(2.8,2.71),(2.8,3.1),(2.0,3.1)) for m in(0,1) for k in range(4)]
    with Pool(3) as p:R=p.map(run,J,chunksize=1)
    for key in sorted({r[0][:3] for r in R}):
        b=min((r for r in R if r[0][:3]==key),key=lambda r:r[1]);l,s,m=key
        print('l',l,'sig',s,['gap','monotone'][m],'min found %.4f'%b[1],'circle %.4f'%(ev(np.tile([1.,0],12),l,s)[m]),'claimed gap bound %.4f'%(2*sin(l/2)/(l/2)*sin(s/2)) if m==0 else '')
