import numpy as np
from math import pi,sin,sqrt
from scipy.optimize import linprog
P=np.polynomial.legendre.leggauss(200); tt=(P[0]+1)*pi/4; tw=P[1]*pi/4
def C(x,q):  # arrays
    out=x/2.0; m=q>1e-9
    G=(x[m]*pi/(2*q[m]))[:,None]*np.sin(2*tt)[None]
    Ph=np.where(G<1,np.sqrt(np.maximum(1-G*G,0))+G*np.arcsin(np.minimum(G,1)),G*pi/2)
    out[m]=2*q[m]/pi**2*(Ph@tw); return out
def states(l,lam,nf=300,nm=60):
    r=sin(l/2)/(l/2); f=np.linspace(0,min(l,pi),nf)
    X=1-(f-2*np.sin(f/2))/l
    s=np.linspace(0,1,nm)
    m=(r+(X[:,None]-r)*s[None]).ravel(); n=np.repeat(2*np.sin(f/2)/l,nm)
    return m,n,C(lam*m,n/m),r
def solve(l,lam,umin=pi,umax=3*pi,curv=True,nu=121):
    m,n,c,r=states(l,lam)
    w=np.r_[0,np.linspace(.002,3,1500),np.linspace(3,30,800)]
    def sq(u):  # |int_0^u e^{iwt}|^2
        return np.where(w<1e-9,u*u,4*np.sin(w*u/2)**2/np.maximum(w,1e-9)**2)
    K=len(m); W=len(w)
    Aeq=np.zeros((4,K+W)); beq=[1,1,0,0]
    Aeq[0,:K]=1; Aeq[1,K:]=1
    Aeq[2,:K]=m*m; Aeq[2,K:]=-sq(l)/l**2
    Aeq[3,:K]=n*n; Aeq[3,K:]=-(4*np.sin(w*l/2)**2)/l**2
    us=np.linspace(umin,umax,nu)
    A=np.zeros((len(us)+1,K+W)); b=np.zeros(len(us)+1)
    for i,u in enumerate(us): A[i,K:]=-sq(u); b[i]=-4
    A[-1,K:]=w*w; b[-1]=1
    res=linprog(np.r_[-c,np.zeros(W)],A_ub=A,b_ub=b,A_eq=Aeq,b_eq=beq,bounds=(0,None),method='highs')
    x=res.x; st=[(round(float(m[i]),3),round(float(n[i]),3),round(float(x[i]),3)) for i in np.nonzero(x[:K]>1e-4)[0]]
    sp=[(round(float(w[i]),3),round(float(x[K+i]),3)) for i in np.nonzero(x[K:]>1e-4)[0]]
    act=[(round(float(us[i]),2),round(float(-res.ineqlin.marginals[i]),5)) for i in range(len(us)) if res.ineqlin.marginals[i]<-1e-7]
    return -res.fun,st,sp,act,c
for l in [3.1,3.4,3.8]:
    for lam in [.52,.55]:
        v,st,sp,act,c=solve(l,lam)
        print(f"l={l} lam={lam} LPbound={v:.5f} maxstate={c.max():.5f} 1/pi={1/pi:.5f}\n   states {st}\n   spectrum {sp[:8]}\n   active u {act}",flush=True)
