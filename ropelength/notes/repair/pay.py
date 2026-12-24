# max of P = |det(M1,M2,u)|/rho^2 (1-beta/pi-lam*rho)_+ ; mode near: one rope, window centres sigma apart;
# mode far: two windows with all points >=2 apart, |p2-p1| = sigma (=rho prescribed)
import numpy as np, sys, time
from scipy.optimize import minimize
h=0.2
def solve(mode,l,sig,lam,rng,budget):
    w=int(round(l/h)); ws=np.ones(w+1); ws[0]=ws[-1]=.5; ws/=ws.sum(); L=w*h
    if mode=='near':
        k=int(round(sig/h)); N=w+k+1; o2=k; segs=[(0,N)]
    else: N=2*(w+1); o2=w+1; segs=[(0,w+1),(w+1,N)]
    W1=np.zeros(N); W1[:w+1]=ws; W2=np.zeros(N); W2[o2:o2+w+1]=ws
    D1=np.zeros(N); D1[w]=1/L; D1[0]=-1/L; D2=np.zeros(N); D2[o2+w]=1/L; D2[o2]=-1/L
    A=np.array([W2-W1,D1,D2])   # u-vector, M1, M2 as linear maps
    e=np.array([(i,i+1) for a,b in segs for i in range(a,b-1)]); c=np.array([(i,i+2) for a,b in segs for i in range(a,b-2)])
    I,J=np.triu_indices(N,1)
    if mode=='near': keep=(J-I)*h>=np.pi
    else: keep=(I<o2)&(J>=o2)
    I,J=I[keep],J[keep]
    def val(v):
        d,M1,M2=v; r=np.linalg.norm(d); u=d/r
        a=M1-(M1@u)*u; b=M2-(M2@u)*u
        na=np.linalg.norm(a)+1e-12; nb=np.linalg.norm(b)+1e-12
        det=np.cross(M1,M2)@u
        beta=np.arccos(min(abs(a@b)/(na*nb),1.0))
        return det*(1-beta/np.pi-lam*r)/r**2
    def two(v):   # det>=0 and factor>=0 are imposed as constraints
        d,M1,M2=v; r=np.linalg.norm(d); u=d/r
        a=M1-(M1@u)*u; b=M2-(M2@u)*u
        beta=np.arccos(min(abs(a@b)/(np.linalg.norm(a)*np.linalg.norm(b)+1e-12),1.0))
        return np.array([np.cross(M1,M2)@u,1-beta/np.pi-lam*r])
    def obj(z):
        X=z.reshape(N,3); return -100*val(A@X)
    def grad(z):
        X=z.reshape(N,3); v=A@X; g=np.zeros((3,3))
        for i in range(3):
            for j in range(3):
                d=np.zeros((3,3)); d[i,j]=1e-6; g[i,j]=(val(v+d)-val(v-d))/2e-6
        return -100*(A.T@g).ravel()
    ne=len(e); nc=len(c); np_=len(I)
    def eq(z):
        X=z.reshape(N,3); d=X[e[:,1]]-X[e[:,0]]; r=list((np.sum(d*d,1)-h*h)/h)+list(X[0])
        if mode=='far': r.append(np.sum((A[0]@X)**2)-sig*sig)
        return np.array(r)
    def eqj(z):
        X=z.reshape(N,3); d=X[e[:,1]]-X[e[:,0]]; m=ne+3+(mode=='far'); Jm=np.zeros((m,N,3)); r=np.arange(ne)
        Jm[r,e[:,1]]=2*d/h; Jm[r,e[:,0]]=-2*d/h
        for t in range(3): Jm[ne+t,0,t]=1
        if mode=='far': Jm[-1]=2*np.outer(A[0],A[0]@X)
        return Jm.reshape(m,3*N)
    def inq(z):
        X=z.reshape(N,3); d=X[c[:,0]]+X[c[:,1]]; dd=X[c[:,1]]-2*X[c[:,0]+1]+X[c[:,0]]
        D=X[I]-X[J]
        return np.r_[two(A@X),(h**4-np.sum(dd*dd,1))/h**3,(np.sum(D*D,1)-4)/4]
    def inqj(z):
        X=z.reshape(N,3); dd=X[c[:,1]]-2*X[c[:,0]+1]+X[c[:,0]]; D=X[I]-X[J]; Jm=np.zeros((nc+np_,N,3))
        r=np.arange(nc); g=-2*dd/h**3; Jm[r,c[:,0]]=g; Jm[r,c[:,0]+1]=-2*g; Jm[r,c[:,1]]=g
        r=nc+np.arange(np_); Jm[r,I]=D/2; Jm[r,J]=-D/2
        v=A@X; g=np.zeros((2,3,3))
        for i in range(3):
            for j in range(3):
                d=np.zeros((3,3)); d[i,j]=1e-6; g[:,i,j]=(two(v+d)-two(v-d))/2e-6
        return np.r_[np.array([(A.T@g[0]).ravel(),(A.T@g[1]).ravel()]),Jm.reshape(nc+np_,3*N)]
    def path(n):
        T=rng.normal(size=3); T/=np.linalg.norm(T); k=rng.normal(size=3); P=[np.zeros(3)]
        for i in range(n-1):
            if rng.random()<.1: k=rng.normal(size=3)
            kk=k-(k@T)*T; T=T+h*rng.uniform(.5,1)*kk/np.linalg.norm(kk); T/=np.linalg.norm(T); P.append(P[-1]+h*T)
        return np.array(P)
    best=0; bz=None; t0=time.time(); n=0
    while time.time()-t0<budget:
        if mode=='near': X=path(N)
        else:
            a=path(w+1); b=path(w+1); d=rng.normal(size=3); d*=max(sig,1.9)/np.linalg.norm(d); X=np.r_[a,b-ws@b+ws@a+d]
        z0=(X-X[0]).ravel()
        if bz is not None and rng.random()<.3: z0=bz+rng.normal(size=3*N)*.1
        r=minimize(obj,z0,jac=grad,method='SLSQP',constraints=[{'type':'eq','fun':eq,'jac':eqj},{'type':'ineq','fun':inq,'jac':inqj}],options={'maxiter':100,'ftol':1e-8}); n+=1
        if abs(eq(r.x)).max()<1e-4 and inq(r.x).min()>-1e-3:
            v=val(A@r.x.reshape(N,3))
            # accept only when the clipped factor is positive
            d,M1,M2=A@r.x.reshape(N,3); rr=np.linalg.norm(d)
            if abs(v)>best and v>0 and np.cross(M1,M2)@d>0: best=v; bz=r.x
    return best,n
