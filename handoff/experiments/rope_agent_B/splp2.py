import numpy as np,sys,time
from math import pi,sin
from scipy.optimize import linprog
exec(open('splp.py').read().split('def states')[0])
zz=np.linspace(0,30,3001); Hz=C(zz,np.ones_like(zz))
def Cf(x,q):
    q=np.maximum(q,1e-9); z=x/q
    return np.where(z<30,q*np.interp(z,zz,Hz),x/2)
S=48; P=8
def windows(U,l):          # U: (B,P,2) curvature vectors in parallel frame, |.|<=1 after clipping
    B=len(U); h=l/S
    nr=np.linalg.norm(U,axis=2,keepdims=True); U=U/np.maximum(nr,1)
    F=np.tile(np.eye(3),(B,1,1)); T=np.empty((B,S+1,3)); T[:,0]=F[:,0]; k2=np.zeros(B)
    for i in range(S):
        a,b=U[:,i*P//S,0],U[:,i*P//S,1]; k=np.hypot(a,b); k2+=k*k/S
        kk=np.maximum(k,1e-12)[:,None]
        nv=(a[:,None]*F[:,1]+b[:,None]*F[:,2])/kk
        ax=np.cross(F[:,0],nv); c=np.cos(k*h)[:,None,None]; s=np.sin(k*h)[:,None,None]
        axn=ax[:,None,:]
        F=F*c+np.cross(axn,F)*s+axn*(F*axn).sum(2,keepdims=True)*(1-c)
        T[:,i+1]=F[:,0]
    return T,k2
def feats(U,l,lam):
    T,k2=windows(U,l); feat=[]
    cum=np.concatenate([np.zeros((len(U),1,3)),np.cumsum((T[:,1:]+T[:,:-1])/2,1)],1)
    for j,(i0,i1) in enumerate([(0,S),(8,S-8),(16,S-16)]):
        L=l*(i1-i0)/S
        m=(cum[:,i1]-cum[:,i0])/(i1-i0); d=(T[:,i1]-T[:,i0])/L
        feat+=[(m*m).sum(1),(d*d).sum(1)]
        if j==0:
            mm=np.maximum(np.linalg.norm(m,axis=1),1e-9)
            q=np.linalg.norm(np.cross(m,d),axis=1)/mm**2; cost=Cf(lam*mm,q)
    feat.append(k2)
    return np.stack(feat,1),cost
w=np.r_[0,np.linspace(.004,3,750),np.linspace(3,30,500)]
def sq(u): return np.where(w<1e-9,u*u,4*np.sin(w*u/2)**2/np.maximum(w,1e-9)**2)
def master(F,c,l,us):
    K=len(c);W=len(w);nf=F.shape[1]
    Aeq=np.zeros((2+nf,K+W)); beq=np.r_[1,1,np.zeros(nf)]
    Aeq[0,:K]=1; Aeq[1,K:]=1; Aeq[2:,:K]=F.T
    L=[l,l*2/3,l/3]
    sp=[]
    for x in L: sp+=[sq(x)/x**2,4*np.sin(w*x/2)**2/x**2]
    sp.append(w*w)
    Aeq[2:,K:]=-np.array(sp)
    A=np.zeros((len(us),K+W))
    for i,u in enumerate(us): A[i,K:]=-sq(u)
    res=linprog(np.r_[-c,np.zeros(W)],A_ub=A,b_ub=-4*np.ones(len(us)),A_eq=Aeq,b_eq=beq,bounds=(0,None),method='highs')
    y=res.eqlin.marginals   # for min(-c)
    return -res.fun,res.x,(-y[0],-y[2:])
def run(l,lam,T=50):
    rng=np.random.default_rng(0); us=np.linspace(pi,3*pi,81)
    base=[]
    for k in np.linspace(0,1,9):
        for tw in np.linspace(0,3,25):
            a=(np.arange(P)+.5)*l/P*tw; base.append(k*np.stack([np.cos(a),np.sin(a)],1))
    U=np.array(base+list(rng.normal(size=(1500,P,2))*1.5))
    F,c=feats(U,l,lam); t0=time.time(); it=0; hist=[]
    while True:
        v,x,(y0,y)=master(F,c,l,us)
        # pricing: windows with cost - y.F > y0
        red=c-F@y-y0
        idx=np.argsort(red)[::-1][:150]
        Um=U[idx]; cur=red[idx].copy()
        Um=np.concatenate([Um,rng.normal(size=(150,P,2))*1.5]); Fn,cn=feats(Um[150:],l,lam); cur=np.r_[cur,cn-Fn@y-y0]
        nr=np.linalg.norm(Um,axis=2,keepdims=True); Um=Um/np.maximum(nr,1)
        step=.5
        for j in range(45):
            V=Um+step*rng.normal(size=Um.shape)*(rng.random((len(Um),P,1))<.4)
            V=V/np.maximum(np.linalg.norm(V,axis=2,keepdims=True),1)
            Fv,cv=feats(V,l,lam); rv=cv-Fv@y-y0; b=rv>cur; Um[b]=V[b]; cur[b]=rv[b]
            step=max(.03,step*.93)
        best=cur.max(); it+=1
        print(f"l={l} it {it} LP {v:.5f} maxviol {best:.5f} upper {v+max(best,0):.5f} t={time.time()-t0:.0f}",flush=True)
        if best<5e-4 or time.time()-t0>T: break
        add=cur>1e-5; Fv,cv=feats(Um[add],l,lam)
        U=np.concatenate([U,Um[add]]); F=np.concatenate([F,Fv]); c=np.r_[c,cv]
    return v,x,F,c,U
if __name__=='__main__':
    l,lam=float(sys.argv[1]),float(sys.argv[2])
    v,x,F,c,U=run(l,lam,float(sys.argv[3]))
    K=len(c)
    for i in np.nonzero(x[:K]>1e-3)[0]: print("state w=%.3f cost %.4f feats"%(x[i],c[i]),np.round(F[i],3))
    print("spectrum",[(round(float(w[i]),3),round(float(x[K+i]),3)) for i in np.nonzero(x[K:]>1e-3)[0]])
