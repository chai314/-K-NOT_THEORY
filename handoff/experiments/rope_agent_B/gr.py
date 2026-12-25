# Gram relaxation of a local piece = curve with curvature<=1 in R^d (d large). Worst mean of k window samples.
import numpy as np,time,sys
from math import pi
exec(open('splp2.py').read().split('w=np.r_')[0])
h=pi/24; SUB=4
def run(d,k,l,lam,T=25,H=pi/2,seed=1):
    nw=int(round(l/h)); nH=int(round(H/h)); n=(nw+nH+SUB-1)//SUB; S=n*SUB; l=nw*h
    off=np.round(np.linspace(0,nH,k)).astype(int)
    wt=np.ones(k)/k
    if k>8: wt=np.ones(k); wt[0]=wt[-1]=.5; wt/=wt.sum()
    rng=np.random.default_rng(seed); B=120
    def ev(U):
        B=len(U); Tn=np.zeros((B,S+1,d)); Tn[:,0,0]=1; t=Tn[:,0].copy()
        for i in range(S):
            u=U[:,i//SUB]; nv=u-(u*t).sum(1,keepdims=True)*t
            nn=np.linalg.norm(nv,axis=1); kk=np.minimum(np.linalg.norm(u,axis=1),1)
            a=np.where(nn>1e-6,kk*h,0.0); nv/=np.maximum(nn,1e-6)[:,None]
            t=np.cos(a)[:,None]*t+np.sin(a)[:,None]*nv; t/=np.linalg.norm(t,axis=1)[:,None]; Tn[:,i+1]=t
        g=np.concatenate([np.zeros((B,1,d)),np.cumsum((Tn[:,1:]+Tn[:,:-1])/2*h,1)],1)
        m=(g[:,off+nw]-g[:,off])/l; dd=(Tn[:,off+nw]-Tn[:,off])/l
        mm=np.maximum(np.linalg.norm(m,axis=2),1e-9)
        perp=np.sqrt(np.maximum((dd*dd).sum(2)-((dd*m).sum(2)/mm)**2,0))
        c=Cf(lam*mm,perp/mm)
        v=np.zeros(B)
        for j in range(24,S+1):
            ch=np.linalg.norm(g[:,j:]-g[:,:-j],axis=2); v=np.maximum(v,np.maximum(2-ch,0).max(1))
        return c@wt,v
    U=rng.normal(size=(B,n,d))*.6
    a=np.arange(n)*SUB*h
    for i in range(70):   # coils, serpentines, noisy circles
        U[i]=0
        tw=i*.05
        if i<50: U[i,:,1]=np.cos(tw*a); U[i,:,2]=np.sin(tw*a)
        else: U[i,:,1]=np.where(((a+(i-50)*.16)//pi)%2==0,1.,-1.)
    c,v=ev(U); cur=c-3*v; step=.6; t0=time.time(); it=0; phase=0
    while time.time()-t0<T:
        if phase==0 and time.time()-t0>T*.55: phase=1; c,v=ev(U); cur=c-40*v
        V=U+step*rng.normal(size=U.shape)*(rng.random((B,n,1))<.2)
        V/=np.maximum(np.linalg.norm(V,axis=2,keepdims=True),1)
        c,v=ev(V); f=c-(40 if phase else 3)*v; b=f>cur; U[b]=V[b]; cur[b]=f[b]
        if it%40==39:  # recycle the worst third from the best
            o=np.argsort(cur); U[o[:B//6]]=U[o[-(B//6):]]; cur[o[:B//6]]=cur[o[-(B//6):]]
        it+=1; step=max(.02,step*.99) if it%200 else .4
    c,v=ev(U); ok=v<3e-3; i=np.argmax(np.where(ok,c,-1))
    print(f"d={d} k={k} l={l:.3f} lam={lam} H={H:.2f}: worst {c[i]:.4f} viol {v[i]:.4f} it {it}",flush=True)
if __name__=='__main__':
    for a in sys.argv[1:]:
        d,k,l=a.split(','); run(int(d),int(k),float(l),.53)
