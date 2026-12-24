"""Numerical illustration, not part of the proof: tests alpha(K) <= integral of max(|dz|/2,|dtheta|/pi) (ropelength.tex, Theorem 1.3)\non torus knots and rounded lattice polygons, for random views. Needs numpy. Run in this folder."""
import numpy as np
rng=np.random.default_rng(1)
def thick(P):
    n=len(P);d=np.roll(P,-1,0)-P;l=np.linalg.norm(d,axis=1);L=l.sum();T=d/l[:,None]
    turn=np.arccos(np.clip((T*np.roll(T,-1,0)).sum(1),-1,1));cur=(turn/((l+np.roll(l,-1))/2)).max()
    s=np.concatenate([[0],np.cumsum(l)[:-1]]);D=np.linalg.norm(P[:,None]-P[None],axis=2);ar=abs(s[:,None]-s[None]);ar=np.minimum(ar,L-ar)
    r=1/cur
    # points with arc distance > pi r must be at distance >= 2r : find largest radius
    for _ in range(60):
        m=D[ar>np.pi*r].min()/2
        if m>=r:break
        r=max(m,r*.97)
    return r,L
def cost(P,v):
    a=np.cross(v,[1,0,0]) if abs(v[0])<.9 else np.cross(v,[0,1,0]);a/=np.linalg.norm(a);b=np.cross(v,a)
    d=np.roll(P,-1,0)-P;z=d@v;th=np.arctan2(d@b,d@a);t=(np.roll(th,-1)-th+np.pi)%(2*np.pi)-np.pi
    zz=(abs(z)+abs(np.roll(z,-1)))/2
    return np.maximum(zz/2,abs(t)/np.pi).sum()
def torus(p,q,R,r,n):
    t=np.linspace(0,2*np.pi,n,endpoint=False);return np.c_[(R+r*np.cos(q*t))*np.cos(p*t),(R+r*np.cos(q*t))*np.sin(p*t),r*np.sin(q*t)]
def test(name,P,al):
    r,L=thick(P);P=P/r;V=rng.normal(size=(600,3));V/=np.linalg.norm(V,axis=1)[:,None]
    c=np.array([cost(P,v) for v in V]);print(name,'alpha',al,'ropelength of curve %.1f'%(L/r),'min over views %.2f'%c.min(),'mean %.2f'%c.mean(),'mean/R %.4f'%(c.mean()/(L/r)),'OK' if c.min()>=al-1e-6 else 'VIOLATION',flush=True)
    return c.min()-al
for p,q in[(2,3),(3,2),(2,5),(3,4),(4,3),(3,5),(4,5),(5,6),(6,7),(2,9)]:
    best=min(((lambda x:x[1]/x[0])(thick(torus(p,q,1,r,1200))),r) for r in np.arange(.2,.8,.05));test('T(%d,%d)'%(p,q),torus(p,q,1,best[1],1600),p+q)
# lattice polygons with corners rounded by quarter circles of radius 1/2 : thickness 1/2
V={'e':(1,0,0),'w':(-1,0,0),'n':(0,1,0),'s':(0,-1,0),'u':(0,0,1),'d':(0,0,-1)}
w=1e9
for ln in list(open('../arc_index/polygons.txt'))[::4]:
    nm,al,word=ln.split();p=np.zeros(3);pts=[];n=len(word)
    for i in range(n):
        a=np.array(V[word[i]],float);b=np.array(V[word[(i+1)%n]],float);q=p+a
        # from midpoint of edge i to midpoint of edge i+1
        for k in range(8):
            f=np.pi/2*k/8
            pts.append(q-a/2+b/2-b/2*np.cos(f)+a/2*np.sin(f) if abs(a@b)<.5 else q-a/2+a*k/8)
        p=q
    P=np.array(pts)*2;Vv=rng.normal(size=(150,3));Vv/=np.linalg.norm(Vv,axis=1)[:,None]
    m=min(cost(P,v) for v in Vv);w=min(w,m-int(al))
    if m<int(al):print('VIOLATION',nm,al,m)
print('rounded lattice polygons: least (cost-alpha)',round(w,3))
