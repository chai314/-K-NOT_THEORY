# infinite rope = repeated control pattern (screw-periodic), curvature<=1, chords >=2 for arc separation in [pi,3pi].
# cost: average of C(lam*m, q) for the moving average with window l. Is sup < 1/pi = .31831 ?
import numpy as np,sys
from math import pi,sin,sqrt
from scipy.optimize import minimize
from multiprocessing import Pool
R=np.linspace(0,4,801);n=1200;t=(np.arange(n)+.5)/n*pi/2
def Phi(g): return np.where(g<1,np.sqrt(np.maximum(1-g*g,0))+g*np.arcsin(np.minimum(g,1)),g*pi/2)
H=np.array([2/pi**2*np.mean(Phi(pi*x/2*np.sin(2*t)))*pi/2 for x in R])
def C(x,k):
    k=np.maximum(k,1e-9);z=x/k
    return np.where(z<4,k*np.interp(z,R,H),x/2+k*(H[-1]-2))
def T_of(u,P,tot,h):
    N=len(u)//2;w=u.reshape(N,2);nn=np.linalg.norm(w,axis=1);w=w/np.maximum(nn,1)[:,None]
    K=int(round(P/N/h));h2=P/N/K;F=np.eye(3);T=[]
    steps=int(tot/h2)+1;i=0
    while len(T)<steps:
        a,b=w[i%N];i+=1;k=np.hypot(a,b)
        if k<1e-12:T+=[F[0]]*K;continue
        nv=(a*F[1]+b*F[2])/k;ax=np.cross(F[0],nv);th=(np.arange(K)+.5)*h2*k
        T.append(np.cos(th)[:,None]*F[0]+np.sin(th)[:,None]*nv) if False else T.extend(np.cos(th)[:,None]*F[0]+np.sin(th)[:,None]*nv)
        c,s=np.cos(k*h2*K),np.sin(k*h2*K);F=F*c+np.cross(ax,F)*s+np.outer(F@ax,ax)*(1-c)
    return np.array(T[:steps]),h2
def ev(u,P,l,lam):
    T,h=T_of(u,P,P+3*pi+l,.1);g=np.vstack([np.zeros(3),np.cumsum(T,0)*h])
    L=int(round(l/h));np_=int(round(P/h));M=(g[L:L+np_]-g[:np_])/(L*h);dM=(T[L:L+np_]-T[:np_])/(L*h)
    m=np.linalg.norm(M,axis=1);q=np.linalg.norm(np.cross(M,dM),axis=1)/np.maximum(m,1e-6)**2
    cost=C(lam*m,q).mean();a=int(np.ceil(pi/h));b=int(3*pi/h);pen=0;dmin=9
    for j in range(a,b,2):
        d=np.linalg.norm(g[j:j+np_]-g[:np_],axis=1);pen+=np.sum(np.maximum(2-d,0)**2)/np_;dmin=min(dmin,d.min())
    return cost,pen,dmin
def run(a):
    l,lam,P,N,seed=a;rng=np.random.default_rng(seed)
    u=rng.normal(size=2*N)*1.2 if seed else np.tile([1.,.05],N)
    for w in(3,30):
        r=minimize(lambda u:-(ev(u,P,l,lam)[0]-w*ev(u,P,l,lam)[1]),u,method='Powell',options={'maxfev':450});u=r.x
    return (*ev(u,P,l,lam),P,l,lam)
if __name__=='__main__':
    J=[]
    for l in(2.8,3.6):
        s=sin(l/2)/(l/2);lam=1/sqrt(4-2*(1-s*s)) # variance of the circle window (optimistic gap)
        if l<3:lam=1/sqrt(4-l*l/6)
        J+=[(l,lam,P,N,k) for P,N in((4.,4),(6.,5),(2*pi,6),(9.,6)) for k in range(3)]
    with Pool(3) as p:R_=p.map(run,J,chunksize=1)
    for l in(2.8,3.6):
        q=sorted((r for r in R_ if r[4]==l and r[2]>1.97),reverse=True);print('l',l,'lam',round(q[0][5],4) if q else '','straight',round(q[0][5]/2,4) if q else '','limit .3183; feasible runs',len(q))
        for r in q[:4]:print('   cost %.4f const %.3f dmin %.3f period %.2f'%(r[0],1/r[0],r[2],r[3]))
