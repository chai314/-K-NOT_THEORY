import numpy as np,time
from math import pi,sin
exec(open('splp2.py').read().split('w=np.r_')[0])
S=96; P=12
exec("def windows"+open('splp2.py').read().split('def windows')[1].split('def feats')[0])
def ev(U,l,lam,ctx=0.0,pen=20.0):
    T,_=windows(U,l); h=l/S
    g=np.concatenate([np.zeros((len(U),1,3)),np.cumsum((T[:,1:]+T[:,:-1])/2*h,1)],1)
    m=(g[:,S]-g[:,0])/l; d=(T[:,S]-T[:,0])/l; mm=np.maximum(np.linalg.norm(m,axis=1),1e-9)
    q=np.linalg.norm(np.cross(m,d),axis=1)/mm**2
    v=np.zeros(len(U)); j0=int(np.ceil(pi/h))
    for j in range(j0,S+1):
        ch=np.linalg.norm(g[:,j:]-g[:,:-j],axis=2); v=np.maximum(v,np.maximum(2-ch,0).max(1))
    return Cf(lam*mm,q), v, mm, q
def best(l,lam,T=20):
    rng=np.random.default_rng(1); B=300
    U=rng.normal(size=(B,P,2))*.7; U[:100]=np.array([1.,0])+rng.normal(size=(100,P,2))*.3
    U/=np.maximum(np.linalg.norm(U,axis=2,keepdims=True),1)
    c,v,_,_=ev(U,l,lam); cur=c-20*v; step=.6;t0=time.time();it=0
    while time.time()-t0<T:
        V=U+step*rng.normal(size=U.shape)*(rng.random((B,P,1))<.3); V/=np.maximum(np.linalg.norm(V,axis=2,keepdims=True),1)
        c,v,_,_=ev(V,l,lam); f=c-20*v; b=f>cur; U[b]=V[b]; cur[b]=f[b]
        it+=1; step=max(.02,step*.985) if it%200 else .4
    c,v,m,q=ev(U,l,lam); ok=v<2e-3; i=np.argmax(np.where(ok,c,-1))
    return float(c[i]),float(v[i]),float(m[i]),float(q[i]),it
for l in [3.4,3.8,4.4]:
    r=best(l,.53,17); print(l,"pointwise worst admissible window: cost %.4f viol %.4f |p'| %.3f q %.3f it %d"%r,flush=True)
