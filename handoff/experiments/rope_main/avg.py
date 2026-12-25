# whole-curve moving average, window l. gap>=sqrt(4-l^2/6) -> lam=1/that. cost per unit rope length at one point of averaged curve:
# C(m,q)=mean_v max(lam*m*a, q*cosb/(pi sqrt(1-a^2))), m=|avg T|, q=|(avg T')_perp|/m. Maximise over all windows (T path on S^2, speed<=1).
import numpy as np
from math import pi,sin
from scipy.optimize import minimize
from multiprocessing import Pool
n=400;t=(np.arange(n)+.5)/n*pi/2;A,B=np.meshgrid(t,t);S=np.sin(A)*np.cos(A);K=np.cos(B)/pi
R=np.linspace(0,1.5,301);H=np.array([(2/pi)*np.mean(np.maximum(x*S,K))*(pi/2)**2 for x in R]) # k=1
def C(x,k):
    if k<x/1.5: return x/2*1.0 + (H[-1]-.75)*k if k<x/1.5 else 0
    return k*np.interp(x/k,R,H)
def exact(x,k): return (2/pi)*np.mean(np.maximum(x*S,k*K))*(pi/2)**2
def window(u,l):
    N=len(u)//2;h=l/N;w=u.reshape(N,2);nr=np.linalg.norm(w,axis=1);w=w/np.maximum(nr,1)[:,None]
    Fm=np.eye(3);T=[Fm[0]]
    M=np.zeros(3)
    for a,b in w:                       # Bishop frame, curvature vector (a,b)
        k=np.hypot(a,b)
        if k>1e-12:
            ax=(a*Fm[2]*-1+b*Fm[1])*-1/k # rotate T towards a N1+b N2
            nn=(a*Fm[1]+b*Fm[2])/k; th=k*h
            axv=np.cross(Fm[0],nn)
            M+= (sin(th)*Fm[0]+(1-np.cos(th))*nn)/k
            c,s=np.cos(th),np.sin(th)
            Fm=np.array([f*c+np.cross(axv,f)*s+axv*(axv@f)*(1-c) for f in Fm])
        else: M+=Fm[0]*h
    m=M/l;d=(Fm[0]-np.array([1.,0,0]))/l;mm=np.linalg.norm(m)
    return mm,np.linalg.norm(np.cross(m,d))/max(mm*mm,1e-9)
def run(a):
    l,seed=a;rng=np.random.default_rng(seed);lam=(4-l*l/6)**-.5;N=8
    f=lambda u:-exact(lam*window(u,l)[0],window(u,l)[1])
    u0=rng.normal(size=2*N)*1.5 if seed else np.tile([1.,0],N)
    if seed==1:u0=np.tile([.02,0.],N)
    r=minimize(f,u0,method='Powell',options={'maxfev':450})
    return l,-r.fun,window(r.x,l),-f(u0) if seed<2 else 0
if __name__=='__main__':
    ls=(1.,2.,2.5,3.);J=[(l,s) for l in ls for s in range(6)]
    with Pool(3) as p:res=p.map(run,J,chunksize=1)
    for l in ls:
        q=[r for r in res if r[0]==l];b=max(q,key=lambda r:r[1]);lam=(4-l*l/6)**-.5
        print('l',l,'lam %.4f'%lam,'circle %.4f straight %.4f'%(exact(lam*sin(l/2)/(l/2),1),lam/2),'worst window %.4f'%b[1],'const %.3f'%(1/max(b[1],lam/2)),'m,q',np.round(b[2],3))
