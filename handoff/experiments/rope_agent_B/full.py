import numpy as np
exec(open('near.py').read().split('for l in')[0])
n=2000; x=(np.arange(n)+.5)/n   # Delta=b-a has density (l-|D|)/l^2
def D_(l): 
    d=(np.arange(4000)+.5)/4000*2*l-l; w=(l-np.abs(d))/l**2*(2*l/4000); return d,w/w.sum()
for l in [2.0,2.5,2.8,3.0,np.pi]:
    r=np.sin(l/2)/(l/2); g=np.sqrt(4-l*l/6); lam=1/g; V=l*l/12; d,w=D_(l)
    hh=.001; s=np.arange(hh/2,2*np.pi,hh); f=np.array([w@np.cos(np.minimum(np.abs(z+d),np.pi)) for z in s]); F=np.cumsum(f)*hh
    s1=s[np.nonzero(F<=0)[0][0]]-hh
    def B(sig):
        circ=2*r*np.sin(sig/2) if sig<=np.pi else 0
        lem=np.sqrt(max(0,w@(4*np.sin(np.clip(sig-np.abs(d),0,np.pi)/2)**2)-2*V)); return max(circ,lem)
    ss=np.linspace(.5,np.pi+l,1500); Bs=np.array([B(z) for z in ss]); m=np.minimum(np.minimum.accumulate(Bs[::-1])[::-1],g)
    h=r*ss**2/8
    ok=[i for i in range(len(ss)) if ss[i]<=s1 and 2*h[i]<m[i]]
    if not ok: print(l,"no sigma*"); continue
    i=ok[-1]; tail=ss>=ss[i]
    loss=2*np.trapezoid(np.maximum(0,1-lam*Bs[tail])**2/Bs[tail]**2,ss[tail])/16
    Q=lambda f:max(C(z,2*np.sin(f/2)/l/z,lam) for z in (r,1-(f-2*np.sin(f/2))/l))
    sup=max(Q(f) for f in np.linspace(0,min(l,np.pi),101)); cc=C(r,1,lam)
    print(f"l={l:.3f} sig1={s1:.3f} sig*={ss[i]:.3f} m={m[i]:.3f} 2h={2*h[i]:.3f} lam={lam:.4f} circle={cc:.5f} sup={sup:.5f} loss={loss:.5f} total={sup+loss:.5f} const={1/(sup+loss):.4f} min lam*B={lam*Bs[tail].min():.3f}",flush=True)
