import numpy as np
from scipy.integrate import quad
def Phi(x): return np.sqrt(1-x*x)+x*np.arcsin(x) if x<1 else x*np.pi/2
def C(x,Q,lam):
    if Q<1e-9: return x*lam/2
    return Q*2/np.pi**2*quad(lambda t:Phi(lam*x*np.pi/(2*Q)*np.sin(2*t)),0,np.pi/2,limit=200)[0]
for l in [1,2,2.5,3]:
    r=np.sin(l/2)/(l/2); g=np.sqrt(4-l*l/6); lam=1/g; V=l*l/12
    ph=np.linspace(0,l,161); vals=[max(C(x,2*np.sin(f/2)/l/x,lam) for x in (r,1-(f-2*np.sin(f/2))/l)) for f in ph]
    i=int(np.argmax(vals))
    # monotone range sigma1: endpoint integral with clipped cosines
    a=(np.arange(400)+.5)/400*l-l/2; D=(a[:,None]-a[None]).ravel(); D=np.sort(D)
    h=.002; w=np.arange(h/2,2*np.pi,h); f=np.array([np.cos(np.minimum(np.abs(x+D[::16]),np.pi)).mean() for x in w])
    F=np.cumsum(f)*h; neg=np.nonzero(F<=0)[0]; s1=w[neg[0]]-h if len(neg) else w[-1]
    def B(s):
        circ=2*r*np.sin(s/2) if s<=np.pi else 0
        u=np.minimum(s-np.abs(D[::16]),np.pi); lem=np.sqrt(max(0,np.mean(4*np.sin(np.clip(u,0,None)/2)**2)-2*V))
        return max(circ,lem)
    ss=np.linspace(s1,np.pi+l,1500); av=np.array([max(0,1-lam*B(s))**2/B(s)**2 for s in ss])
    loss=2*np.trapezoid(av,ss)/16
    cc=C(r,1,lam)
    print(f"l={l} sig1={s1:.3f} B(sig1)={B(s1):.3f} lamB={lam*B(s1):.3f} circle={cc:.5f} supphi={vals[i]:.5f} at phi={ph[i]:.3f} loss={loss:.5f} total={vals[i]+loss:.5f} const={1/(vals[i]+loss):.4f}",flush=True)
