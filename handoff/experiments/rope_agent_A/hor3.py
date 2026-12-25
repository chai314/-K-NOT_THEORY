# min E sqrt(4-|W|^2), W = centred horizontal part of gamma2-gamma1 (matched by arclength), angle pi*beta of projected means
import numpy as np, sys, time
from scipy.optimize import minimize
FL=float(sys.argv[5]); l=float(sys.argv[1]); N=24; ds=l/N; rng=np.random.default_rng(int(sys.argv[2])); beta=float(sys.argv[3])
C=np.tril(np.ones((N,N)),-1)+.5*np.eye(N)   # midpoint antiderivative
def split(x): return x[:3*N].reshape(N,3), x[3*N:].reshape(N,3)
def Wf(x):
    a,b=split(x); u=(b-a)[:,:2]; W=C@u*ds; return W-W.mean(0)
def val(x): return np.sqrt(np.maximum(4-(Wf(x)**2).sum(1),1e-9)).mean()
def jac_val(x):
    W=Wf(x); r=np.sqrt(np.maximum(4-(W**2).sum(1),1e-9)); g=-(W/r[:,None])/N
    g=g-g.mean(0); gu=C.T@g*ds; J=np.zeros(6*N); 
    J[:3*N].reshape(N,3)[:,:2]=-gu; J[3*N:].reshape(N,3)[:,:2]=gu; return J
def eq(x):
    a,b=split(x); return np.r_[(a*a).sum(1)-1,(b*b).sum(1)-1]
def eqj(x):
    a,b=split(x); J=np.zeros((2*N,6*N))
    for i in range(N): J[i,3*i:3*i+3]=2*a[i]; J[N+i,3*N+3*i:3*N+3*i+3]=2*b[i]
    return J
cm=np.cos(ds)
def cur(x):
    a,b=split(x); return np.r_[(a[1:]*a[:-1]).sum(1)-cm,(b[1:]*b[:-1]).sum(1)-cm]
def curj(x):
    a,b=split(x); J=np.zeros((2*N-2,6*N))
    for o,p,r0 in ((0,a,0),(3*N,b,N-1)):
        for i in range(N-1): J[r0+i,o+3*i:o+3*i+3]=p[i+1]; J[r0+i,o+3*i+3:o+3*i+6]=p[i]
    return J
def ang(x):   # <mu1,mu2> = cos(pi beta)|mu1||mu2|
    a,b=split(x); u=a[:,:2].mean(0); v=b[:,:2].mean(0)
    return np.array([(u@v)**2-np.cos(np.pi*beta)**2*(u@u)*(v@v)])
def angi(x):
    a,b=split(x); u=a[:,:2].mean(0); v=b[:,:2].mean(0)
    return np.array([u@v])
def flip(x,inv=False):   # second window traversed backwards: tangent -b reversed (linear, self-inverse)
    a,b=split(x); return np.r_[a.ravel(),-b[::-1].ravel()]
best=9; t0=time.time(); bx=None; n=0
def path():
    T=rng.normal(size=3);T/=np.linalg.norm(T);k=rng.normal(size=3);P=[]
    for i in range(N):
        if rng.random()<.2: k=rng.normal(size=3)
        kk=k-(k@T)*T; T=T+ds*.99*kk/np.linalg.norm(kk); T/=np.linalg.norm(T); P.append(T)
    return np.array(P).ravel()
while time.time()-t0<float(sys.argv[4]):
    x0=np.r_[path(),path()] if bx is None or rng.random()<.7 else bx+rng.normal(size=6*N)*.2
    z0=np.r_[x0,max(val(x0),val(flip(x0)))]
    pad=lambda f:(lambda z:f(z[:-1])); padj=lambda j:(lambda z:np.c_[j(z[:-1]),np.zeros(len(j(z[:-1])))])
    r=minimize(lambda z:z[-1],z0,jac=lambda z:np.r_[np.zeros(6*N),1.],method='SLSQP',constraints=[{'type':'eq','fun':pad(eq),'jac':padj(eqj)},{'type':'ineq','fun':pad(cur),'jac':padj(curj)},{'type':'eq','fun':pad(ang)},{'type':'ineq','fun':lambda z:np.array([np.sum(z[:-1].reshape(2,N,3)[k,:,:2].mean(0)**2)-FL**2 for k in (0,1)])},
      {'type':'ineq','fun':lambda z:np.array([z[-1]-val(z[:-1]),z[-1]-val(flip(z[:-1]))]),'jac':lambda z:np.array([np.r_[-jac_val(z[:-1]),1.],np.r_[-flip(jac_val(flip(z[:-1])),inv=True),1.]])}],options={'maxiter':200,'ftol':1e-9}); n+=1
    x=r.x[:-1]
    if min(np.linalg.norm(split(x)[k][:,:2].mean(0)) for k in (0,1))>=FL-1e-3 and abs(eq(x)).max()<1e-4 and cur(x).min()>-1e-4 and abs(ang(x))[0]<1e-4 and max(val(x),val(flip(x)))<best: best=max(val(x),val(flip(x))); bx=x
W=Wf(bx); a,b=split(bx)
print(f"FL={FL} two-orient G+={val(bx):.4f} G-={val(flip(bx)):.4f} | "); print(f"l={l} beta={beta} runs={n} minG={best:.4f} lambda={(1-beta)/best:.4f} maxW={np.sqrt((W**2).sum(1)).max():.3f} mu1={a[:,:2].mean(0).round(2)} mu2={b[:,:2].mean(0).round(2)}")
