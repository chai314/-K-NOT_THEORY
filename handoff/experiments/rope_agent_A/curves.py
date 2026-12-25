import numpy as np
from math import pi,sin,sqrt
exec(open('width.py').read().split('for l in (2.8,3.0,pi):')[0])
l=2.9; ds=0.02; r=sin(l/2)/(l/2); w=int(round(l/ds)); l=w*ds
S=np.linspace(.05,pi+l,700); Bv=np.array([B(s,l) for s in S]); Wf=width(l,pi); sstar=2.836
rng=np.random.default_rng(3)
def integ(T0,kappas):
    T=T0; P=[np.zeros(3)]; 
    for k in kappas:
        k=k-(k@T)*T; n=np.linalg.norm(k); 
        if n>0: T2=T*np.cos(n*ds)+k/n*np.sin(n*ds)
        else: T2=T
        P.append(P[-1]+ds*(T+T2)/2); T=T2/np.linalg.norm(T2)
    return np.array(P)
def thick(P,closed):
    n=len(P); i,j=np.triu_indices(n,int(pi/ds)+1); d=(j-i)*ds
    if closed: d=np.minimum(d,n*ds-d)
    D=np.linalg.norm(P[i]-P[j],axis=1); return D[d>=pi].min() if (d>=pi).any() else 9
def check(P,closed,stats):
    n=len(P)
    if closed: Q=np.concatenate([P[-w:],P,P[:w+1]]); 
    else: Q=P
    c=np.concatenate([[[0,0,0]],np.cumsum((Q[1:]+Q[:-1])/2*ds,axis=0)])
    p=(c[w:]-c[:-w])/(w*ds)
    if closed: p=p[w//2:w//2+n]
    N=len(p)
    for k in range(3,min(int((pi+l)/ds),N//2 if closed else N-1),3):
        sig=k*ds
        a=np.roll(p,-k,0) if closed else p[k:]; base=p if closed else p[:-k]
        ch=a-base; D=np.linalg.norm(ch,axis=1)
        stats[0]=min(stats[0],D.min()-np.interp(sig,S,Bv))
        if sig<=sstar and k>10:
            e=ch/D[:,None]
            for i0 in range(0,len(base),23):
                if not closed and i0+k+1>N: break
                arc=p[(i0+np.arange(k+1))%N]; u=np.diff(arc,axis=0)@e[i0]
                stats[1]=min(stats[1],u.min()/ds)
                v=arc-arc[0]; hh=np.linalg.norm(v-np.outer(v@e[i0],e[i0]),axis=1).max()
                stats[2]=max(stats[2],hh-Wf(sig))
def closedcurve(f,M=4000):
    t=np.linspace(0,2*pi,M,endpoint=False); X=f(t)
    d1=(np.roll(X,-1,0)-np.roll(X,1,0))/2; d2=np.roll(X,-1,0)-2*X+np.roll(X,1,0)
    k=(np.linalg.norm(np.cross(d1,d2),axis=1)/np.linalg.norm(d1,axis=1)**3).max()
    i,j=np.triu_indices(M,1); sub=slice(None,None,1)
    Y=X[::4]; T=d1[::4]/np.linalg.norm(d1[::4],axis=1)[:,None]; V=Y[:,None]-Y[None]; D=np.linalg.norm(V,axis=2)+np.eye(len(Y))*99
    crit=(abs((V*T[None]).sum(2))/D<.03)&(abs((V*T[:,None]).sum(2))/D<.03)&(D<99)
    sc=max(k,2/D[crit].min()); X=X*sc*1.01
    seg=np.linalg.norm(np.roll(X,-1,0)-X,axis=1); s=np.concatenate([[0],np.cumsum(seg)]); n=int(s[-1]/ds)
    g=np.arange(n)*s[-1]/n; Z=np.vstack([X,X[:1]])
    return np.stack([np.interp(g,s,Z[:,i]) for i in range(3)],1)
def stadium(m):
    n=int(round((2*pi+2*m)/ds)); s=np.arange(n)*(2*pi+2*m)/n; out=[]
    for x in s:
        if x<m: out.append((x,-1,0))
        elif x<m+pi: a=x-m-pi/2; out.append((m+np.cos(a),np.sin(a),0))
        elif x<2*m+pi: out.append((m-(x-m-pi),1,0))
        else: a=x-2*m-pi+pi/2; out.append((np.cos(a),np.sin(a),0))
    return np.array(out)
def helix(R,c,turns):
    L=sqrt(R*R+c*c); s=np.arange(0,turns*2*pi*L,ds); return np.stack([R*np.cos(s/L),R*np.sin(s/L),c*s/L],1)
trefoil=lambda t:np.stack([(2+np.cos(3*t))*np.cos(2*t),(2+np.cos(3*t))*np.sin(2*t),np.sin(3*t)],1)
cases={'circle':(stadium(0),True),'stadium1':(stadium(1),True),'stadium4':(stadium(4),True),
 'coil':(helix(.6,sqrt(.6-.36),3),False),'coil2':(helix(.85,sqrt(.85-.7225),3),False),'trefoil':(closedcurve(trefoil),True)}
for nm,(P,cl) in cases.items():
    st=[9,9,-9]; check(P,cl,st)
    print(f"{nm:9s} thick(far dist)={thick(P[::3] if len(P)>2000 else P,cl) if len(P)<=2000 else float('nan'):.3f} min(gap-B)={st[0]:.4f} min monotone={st[1]:.3f} max(h-bound)={st[2]:.4f}",flush=True)
# random open curvature-<=1 curves (bang-bang), thickness filtered
acc=0; st=[9,9,-9]; st2=[9,9,-9]; import time; t0=time.time()
while time.time()-t0<40:
    n=int(rng.uniform(4,9)/ds); K=[]
    while len(K)<n:
        v=rng.normal(size=3); v/=np.linalg.norm(v); 
        if rng.random()<.5: v=np.array([0,0,rng.choice([-1.,1])])
        K+=[v*(1 if rng.random()<.85 else 0)]*int(rng.uniform(.3,3)/ds)
    P=integ(np.array([1.,0,0]),K[:n])
    if thick(P,False)>=1.999: acc+=1; check(P,False,st)
print(f"random accepted {acc}: min(gap-B)={st[0]:.4f} min monotone={st[1]:.3f} max(h-bound)={st[2]:.4f}")
