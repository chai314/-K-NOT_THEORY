"""Numerical test of the sign conventions in DynnikovPrasolovThm (Contact.lean): Legendrian polygons built from grid diagrams.
tb is computed with the Gauss integral and the shift along e_z, as in Lean. tb(R) + tb(R^y) must be minus the grid size."""
import numpy as np
from math import pi
def gauss_seg(a0,a1,b0,b1):
    # exact Gauss integral of two segments (solid angle), sign of (1/4pi) int det(a',b',a-b)/|a-b|^3
    r13=b0-a0;r14=b1-a0;r23=b0-a1;r24=b1-a1;r12=a1-a0;r34=b1-b0
    n=[np.cross(r13,r14),np.cross(r14,r24),np.cross(r24,r23),np.cross(r23,r13)]
    if any(np.linalg.norm(v)<1e-13 for v in n): return 0.
    n=[v/np.linalg.norm(v) for v in n]
    s=sum(np.arcsin(np.clip(n[i]@n[(i+1)%4],-1,1)) for i in range(4))
    return s*np.sign(np.cross(r34,r12)@r13)/(4*pi)
def num(a0,a1,b0,b1,N=400):
    t=(np.arange(N)+.5)/N;A=a0+np.outer(t,a1-a0);B=b0+np.outer(t,b1-b0)
    d=A[:,None]-B[None];c=np.cross(a1-a0,b1-b0);return ((d@c)/np.linalg.norm(d,axis=2)**3).mean()/(4*pi)
rng=np.random.default_rng(0)
for _ in range(3):
    p=rng.normal(size=(4,3));p[2:]+=1.5;print('formula check',gauss_seg(*p),num(*p))
def lk(P,Q): 
    return sum(gauss_seg(P[i],P[(i+1)%len(P)],Q[j],Q[(j+1)%len(Q)]) for i in range(len(P)) for j in range(len(Q)))
def leg(verts):
    # grid diagram, edges vertical/horizontal; rotate by 45 degrees: front (y,z); x=-dz/dy; corners joined by x-segments
    n=len(verts);out=[]
    f=[np.array([a+b,b-a],float) for a,b in verts]
    x=[-(f[(i+1)%n]-f[i])[1]/(f[(i+1)%n]-f[i])[0] for i in range(n)]
    for i in range(n):
        out+= [np.array([x[i-1],*f[i]]),np.array([x[i],*f[i]])]
    P=[p for i,p in enumerate(out) if np.linalg.norm(p-out[i-1])>1e-9]
    for i in range(len(P)):   # x dy + dz = 0 on every edge
        d=P[(i+1)%len(P)]-P[i];assert abs(P[i][0]*d[1]+d[2])<1e-9 and abs(P[(i+1)%len(P)][0]*d[1]+d[2])<1e-9
    return np.array(P)
def grid(X,O):
    n=len(X);c=0;v=[]
    while True:
        v+=[(c,X[c]),(c,O[c])];c=X.index(O[c])
        if c==0: return v
def comps(X,O):
    n=len(X);left=set(range(n));r=[]
    while left:
        s=c=min(left);v=[]
        while True:
            v+=[(c,X[c]),(c,O[c])];left.discard(c);c=X.index(O[c])
            if c==s: break
        r.append(v)
    return r
def test(name,X,O):
    cs=comps(X,O);n=len(X)
    A=[leg(v) for v in cs];B=[leg([(-b,a) for a,b in v]) for v in cs]
    e=np.array([0,0,1.])
    res=[]
    for K in (A,B):
        res.append([round(sum(lk(P,Q+eps*e) for P in K for Q in K),4) for eps in(.3,.1,.03,.01)])
    print(name,'components',len(cs),'tb',res[0],'tb of mirror',res[1],'arc index',n)
test('unknot',[0,1],[1,0])
test('trefoil',list(range(5)),[(i+2)%5 for i in range(5)])
test('trefoil, other grid',list(range(5)),[(i+3)%5 for i in range(5)])
test('Hopf',list(range(4)),[(i+2)%4 for i in range(4)])
