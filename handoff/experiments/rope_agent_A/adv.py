import numpy as np, sys
from math import pi,sin,cos,sqrt
from scipy.integrate import quad
def f(t):
    def I(u):
        g=pi*t*np.sin(u)*np.cos(u); return sqrt(1-g*g)+g*np.arcsin(g) if g<1 else g*pi/2
    return 2/pi**2*quad(I,0,pi/2,limit=200)[0]
TT=np.linspace(0,3,601); FT=np.array([f(t) for t in TT])
def F(x,q):
    q=np.maximum(q,1e-9); t=x/q
    return np.where(t<3, q*np.interp(t,TT,FT), x/2)
def helix(l,lam):
    best=(0,0)
    u=np.linspace(pi,3*pi,4000)
    for R in np.linspace(.05,.9999,2000):
        sa=sqrt(R); ca=sqrt(1-R); c=sa*ca; L=sa   # curvature 1
        d=np.sqrt((2*R*np.sin(u/L/2))**2+(c*u/L)**2)
        if d.min()<2: continue
        a=l/2/sa; r=sin(a)/a; m=sqrt(ca*ca+R*r*r)
        v=float(F(lam*m,r/m))
        if v>best[0]: best=(v,R)
    return best
ds=0.005
def avg(kap,l,lam):
    w=int(round(l/ds/2))*2; l=w*ds; n=len(kap)
    th=np.cumsum(np.tile(kap,3))*ds; T=np.exp(1j*th); c=np.concatenate([[0],np.cumsum(T)*ds])
    i=np.arange(n,2*n); M=(c[i+w//2]-c[i-w//2])/l; D=(T[i+w//2-1]-T[i-w//2-1])/l
    m=np.abs(M); k=np.abs((np.conj(M)*D).imag)/m
    return F(lam*m,k/m).mean()
P=lambda a,m: np.concatenate([np.ones(int(round(a/ds))),np.zeros(int(round(m/ds)))])
for l,lam in ((3.0,.5171),(3.0,.6325)):
    v,R=helix(l,lam)
    print(f"l={l} lam={lam} 1/pi={1/pi:.5f} straight={lam/2:.4f} circle={float(F(lam*sin(l/2)/(l/2),1)):.5f} worst (*)-helix={v:.5f} at R={R:.3f}")
    for m in (0,.3,1,2,pi,6):
        s=P(pi,m); print(f"   stadium m={m:.2f}: {avg(s,l,lam):.5f}  serpentine: {avg(np.concatenate([s,-s]),l,lam):.5f}")
