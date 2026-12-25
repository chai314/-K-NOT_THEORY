import numpy as np,time,sys
from math import pi,sin
exec(open('splp2.py').read().split('w=np.r_')[0])
h=pi/24
exec("def windows"+open('splp2.py').read().split('def windows')[1].split('def feats')[0].replace('h=l/S','S=U.shape[1]*SUB; h=l/S').replace('i*P//S','i//SUB'))
SUB=4
def ev(U,lam,nw):   # pieces of length SUB*h
    n=U.shape[1]; L=n*SUB*h
    T,_=windows(U,L); S=n*SUB
    g=np.concatenate([np.zeros((len(U),1,3)),np.cumsum((T[:,1:]+T[:,:-1])/2*h,1)],1)
    l=nw*h
    m=(g[:,nw:]-g[:,:-nw])/l; d=(T[:,nw:]-T[:,:-nw])/l; mm=np.maximum(np.linalg.norm(m,axis=2),1e-9)
    q=np.linalg.norm(np.cross(m,d),axis=2)/mm**2; c=Cf(lam*mm,q)
    w=np.ones(c.shape[1]); w[0]=w[-1]=.5
    if PTS: w=np.zeros(c.shape[1]); w[0]=w[-1]=1
    v=np.zeros(len(U))
    for j in range(24,S+1):
        ch=np.linalg.norm(g[:,j:]-g[:,:-j],axis=2); v=np.maximum(v,np.maximum(2-ch,0).max(1))
    return c@w/w.sum(), v
def best(nw,H,lam,T):
    rng=np.random.default_rng(1); B=150; n=(nw+H*24)//SUB if False else (nw+int(H*24))//SUB
    U=rng.normal(size=(B,n,2))*.7
    U[:50]=np.array([1.,0])+rng.normal(size=(50,n,2))*.4
    a=np.arange(n)*SUB*h
    for i in range(50,90):   # coils and serpentines
        tw=(i-50)*.06; U[i]=np.stack([np.cos(tw*a),np.sin(tw*a)],1)
    for i in range(90,100):
        U[i]=np.stack([np.where((a//pi)%2==0,1.,-1.),0*a],1)
    U/=np.maximum(np.linalg.norm(U,axis=2,keepdims=True),1)
    c,v=ev(U,lam,nw); cur=c-3*v; step=.6;t0=time.time();it=0
    while time.time()-t0<T:
        V=U+step*rng.normal(size=U.shape)*(rng.random((B,n,1))<.2); V/=np.maximum(np.linalg.norm(V,axis=2,keepdims=True),1)
        c,v=ev(V,lam,nw); f=c-(3 if time.time()-t0<T*.6 else 30)*v
        if it==0 or True:
            if time.time()-t0>=T*.6 and it>0 and 'sw' not in globals():
                pass
        b=f>cur; U[b]=V[b]; cur[b]=f[b]; it+=1; step=max(.03,step*.99) if it%250 else .4
    c,v=ev(U,lam,nw); ok=v<3e-3; i=np.argmax(np.where(ok,c,-1))
    return float(c[i]),float(v[i]),it
PTS=int(sys.argv[1])
nw=int(round(3.4/h))
for H in [pi/2,5*pi/6,pi]:
    r=best(nw,H,.53,22); print("l=%.3f H=%.2f segment-average worst %.4f viol %.4f it %d"%(nw*h,H,*r),flush=True)
