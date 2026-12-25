# least barycentre gap h of two windows (length l, curvature<=1, all pairs >=2), line angle pi*beta of projections
import numpy as np, sys, time
from scipy.optimize import minimize
N=int(sys.argv[4]) if len(sys.argv)>4 else 15; rng=np.random.default_rng(int(sys.argv[1])); l=float(sys.argv[2]); ds=l/(N-1)
w=np.ones(N); w[0]=w[-1]=.5; w/=w.sum(); n=3*N; I=np.arange(N)
def un(z): return z[:n].reshape(N,3), z[n:2*n].reshape(N,3), z[-1]
def eqf(z,c2):
    a,b,h=un(z); e=[]
    for p in (a,b): e+=list((np.sum(np.diff(p,axis=0)**2,1)-ds*ds)/ds)
    e+=list(w@a); e+=list(w@b-np.array([0,0,-h]))
    u=(a[-1]-a[0])[:2]/l; v=(b[-1]-b[0])[:2]/l
    e.append((u@v)**2-c2*(u@u)*(v@v)); return np.array(e)
def eqj(z,c2):
    a,b,h=un(z); m=2*(N-1)+7; J=np.zeros((m,2*n+1)); r=0
    for o,p in ((0,a),(n,b)):
        d=np.diff(p,axis=0)
        for i in range(N-1):
            J[r,o+3*i:o+3*i+3]=-2*d[i]/ds; J[r,o+3*i+3:o+3*i+6]=2*d[i]/ds; r+=1
    for o in (0,n):
        for c in range(3): J[r,o+c::3][:N]=w; r+=1
    J[r-1,-1]=1
    u=(a[-1]-a[0])[:2]/l; v=(b[-1]-b[0])[:2]/l; uv=u@v
    gu=2*uv*v-2*c2*u*(v@v); gv=2*uv*u-2*c2*v*(u@u)
    J[r,3*(N-1):3*(N-1)+2]=gu/l; J[r,0:2]=-gu/l; J[r,n+3*(N-1):n+3*(N-1)+2]=gv/l; J[r,n:n+2]=-gv/l
    return J
def inf(z):
    a,b,h=un(z); out=[]
    for p in (a,b):
        d=p[2:]-2*p[1:-1]+p[:-2]; out+=list((ds**4-np.sum(d*d,1))/ds**3)
    D=a-b; out+=list((np.sum(D*D,1)-4)/4); out.append((a[-1]-a[0])[:2]@(b[-1]-b[0])[:2]/l**2)
    for p in (a,b): u=(p[-1]-p[0])[:2]/l; out.append(u@u-.04)
    return np.array(out)
def inj(z):
    a,b,h=un(z); m=2*(N-2)+N+1+2; J=np.zeros((m,2*n+1)); r=0
    for o,p in ((0,a),(n,b)):
        d=p[2:]-2*p[1:-1]+p[:-2]
        for i in range(N-2):
            g=-2*d[i]/ds**3
            J[r,o+3*i:o+3*i+3]=g; J[r,o+3*i+3:o+3*i+6]=-2*g; J[r,o+3*i+6:o+3*i+9]=g; r+=1
    D=a-b
    for i in range(N):
        J[r,3*i:3*i+3]=D[i]/2; J[r,n+3*i:n+3*i+3]=-D[i]/2; r+=1
    u=(a[-1]-a[0])[:2]/l; v=(b[-1]-b[0])[:2]/l
    J[r,3*(N-1):3*(N-1)+2]=v/l; J[r,0:2]=-v/l; J[r,n+3*(N-1):n+3*(N-1)+2]=u/l; J[r,n:n+2]=-u/l; r+=1
    for o,p in ((0,a),(n,b)):
        u=(p[-1]-p[0])[:2]/l; J[r,o+3*(N-1):o+3*(N-1)+2]=2*u/l; J[r,o:o+2]=-2*u/l; r+=1
    return J
obj=lambda z:z[-1]; oj=np.r_[np.zeros(2*n),1.]
def start():
    z=np.zeros(2*n+1); h=rng.uniform(1.8,3)
    for o,z0 in ((0,0),(n,-h)):
        T=rng.normal(size=3); T[2]*=.3; T/=np.linalg.norm(T); k=rng.normal(size=3); p=[np.zeros(3)]
        k*=rng.uniform(0,1)/np.linalg.norm(k)
        for i in range(N-1):
            kk=k-(k@T)*T; T=T+ds*kk; T/=np.linalg.norm(T); p.append(p[-1]+ds*T)
        p=np.array(p); p-=w@p; p[:,2]+=z0; z[o:o+n]=p.ravel()
    z[-1]=h; return z
def run(beta,z0):
    c2=np.cos(np.pi*beta)**2
    r=minimize(obj,z0,jac=lambda z:oj,method='SLSQP',constraints=[{'type':'eq','fun':eqf,'jac':eqj,'args':(c2,)},{'type':'ineq','fun':inf,'jac':inj}],options={'maxiter':200,'ftol':1e-8})
    ok=inf(r.x).min()>-1e-4 and abs(eqf(r.x,c2)).max()<1e-4 and r.x[-1]>0
    return (r.x[-1] if ok else 9),r.x
betas=[0,.08]; best={b:(9,None) for b in betas}; t0=time.time(); T=float(sys.argv[3]); cnt=0
while time.time()-t0<T:
    for b in betas:
        p=rng.random()
        if p<.5 or best[b][1] is None: z0=start()
        elif p<.75: z0=best[b][1]+rng.normal(size=2*n+1)*.15
        else:
            o=[x for x in betas if best[x][1] is not None]; z0=best[o[rng.integers(len(o))]][1]
        v,x=run(b,z0); cnt+=1
        if v<best[b][0]: best[b]=(v,x)
        if time.time()-t0>T: break
print("l",l,"runs",cnt)
for b in betas: print(b,round(best[b][0],4),"need lambda>=",round((1-b)/best[b][0],4))
