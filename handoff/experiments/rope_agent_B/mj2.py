import numpy as np,time,sys
from math import pi,sin
from scipy.spatial import ConvexHull
exec(open('splp2.py').read().split('w=np.r_')[0])
h=pi/24; SUB=4; nw=int(round(3.4/h)); l=nw*h; lam=.53; Dmin=2*sin(l/2)
dt,dD=0.2,0.1; NT=10; ND=int(np.ceil((l-Dmin)/dD))
def planes(lo,hi,Dl,Dh):
    t=np.sqrt(np.linspace(lo*lo,hi*hi,41)); D=np.sqrt(np.linspace(Dl*Dl,Dh*Dh,41))
    T,DD=np.meshgrid(t,D); T,DD=T.ravel(),DD.ravel()
    ok=DD<=l-(2*np.arcsin(np.minimum(T/2,1))-T)+.02; T,DD=T[ok],DD[ok]
    if len(T)<10 or np.ptp(T)==0 or np.ptp(DD)==0: return np.array([[.3375,0,0]])
    f=Cf(lam*DD/l,np.maximum(T/DD,1e-9)); P=np.stack([T*T,DD*DD,f],1)
    base=np.stack([T*T,DD*DD,0*f],1)
    H=ConvexHull(np.vstack([P,base]))
    e=H.equations; e=e[e[:,2]>1e-6]   # n.x+off=0, upper facets
    return np.stack([-e[:,3]/e[:,2],-e[:,0]/e[:,2],-e[:,1]/e[:,2]],1)
cache={}
def env(i,j,hl,X,Y):
    k=(i,j,hl)
    if k not in cache:
        t0,t1=i*dt,min(2,(i+1)*dt); d0,d1=Dmin+j*dD,min(l,Dmin+(j+1)*dD); d=hl*h
        w=min(2*d,t1*d+d*d)
        cache[k]=planes(max(0,t0-2*d),min(2,t1+2*d),max(Dmin,d0-w),min(l,d1+w))
    p=cache[k]
    return (p[:,0]+np.outer(X,p[:,1])+np.outer(Y,p[:,2])).min(1)
def run(refs,H,T,d=8,seed=1):
    nH=int(round(H/h)); off=np.round(np.linspace(0,nH,9)).astype(int); n=(nw+nH+SUB-1)//SUB; S=n*SUB
    ri=[int(np.argmin(abs(off*h-r))) for r in refs]
    wt=np.ones(9); wt[0]=wt[-1]=.5; wt/=8
    rng=np.random.default_rng(seed); B=100
    def ev(U):
        B=len(U); Tn=np.zeros((B,S+1,d)); Tn[:,0,0]=1; t=Tn[:,0].copy()
        for i in range(S):
            u=U[:,i//SUB]; nv=u-(u*t).sum(1,keepdims=True)*t
            nn=np.linalg.norm(nv,axis=1); a=np.where(nn>1e-6,np.minimum(np.linalg.norm(u,axis=1),1)*h,0.)
            nv/=np.maximum(nn,1e-6)[:,None]
            t=np.cos(a)[:,None]*t+np.sin(a)[:,None]*nv; t/=np.linalg.norm(t,axis=1)[:,None]; Tn[:,i+1]=t
        g=np.concatenate([np.zeros((B,1,d)),np.cumsum((Tn[:,1:]+Tn[:,:-1])/2*h,1)],1)
        D=np.linalg.norm(g[:,off+nw]-g[:,off],axis=2); D=np.clip(D,Dmin,l)
        tau=np.minimum(np.linalg.norm(Tn[:,off+nw]-Tn[:,off],axis=2),2)
        X,Y=tau**2,D**2; acc=np.zeros((B,9))
        # box of the reference window(s): each sample uses the nearest reference
        near=[min(ri,key=lambda r:abs(off[s]-off[r])) for s in range(9)]
        for s in range(9):
            r=near[s]; hl=int(abs(off[s]-off[r]))
            ii=np.minimum((tau[:,r]/dt).astype(int),NT-1); jj=np.minimum(((D[:,r]-Dmin)/dD).astype(int),ND-1)
            key=ii*100+jj
            for kk in np.unique(key):
                m=key==kk; acc[m,s]=env(kk//100,kk%100,hl,X[m,s],Y[m,s])
        v=np.zeros(B)
        for j in range(24,S+1):
            ch=np.linalg.norm(g[:,j:]-g[:,:-j],axis=2); v=np.maximum(v,np.maximum(2-ch,0).max(1))
        return acc@wt,v
    U=rng.normal(size=(B,n,d))*.6; a=np.arange(n)*SUB*h
    for i in range(70):
        U[i]=0; tw=i*.05
        if i<50: U[i,:,1]=np.cos(tw*a); U[i,:,2]=np.sin(tw*a)
        else: U[i,:,1]=np.where(((a+(i-50)*.16)//pi)%2==0,1.,-1.)
    c,v=ev(U); cur=c-3*v; step=.6; t0=time.time(); it=0; ph=0; init=c[v<3e-3].max() if (v<3e-3).any() else 0
    while time.time()-t0<T:
        if ph==0 and time.time()-t0>T*.55: ph=1; c,v=ev(U); cur=c-40*v
        V=U+step*rng.normal(size=U.shape)*(rng.random((B,n,1))<.2); V/=np.maximum(np.linalg.norm(V,axis=2,keepdims=True),1)
        c,v=ev(V); f=c-(40 if ph else 3)*v; b=f>cur; U[b]=V[b]; cur[b]=f[b]
        if it%40==39:
            o=np.argsort(cur); U[o[:B//6]]=U[o[-(B//6):]]; cur[o[:B//6]]=cur[o[-(B//6):]]
        it+=1; step=max(.02,step*.99) if it%200 else .4
    c,v=ev(U); ok=v<3e-3; i=np.argmax(np.where(ok,c,-1))
    print(f"refs={refs} H={H:.2f}: worst majorised mean {c[i]:.4f} (best start {init:.4f}) viol {v[i]:.4f} it {it}",flush=True)
if __name__=='__main__':
    if sys.argv[1]=='1': run([pi/2],pi,60)
    else: run([pi/4,3*pi/4],pi,60)
