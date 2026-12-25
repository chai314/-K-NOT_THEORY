exec(open('width.py').read().split('for l in (2.8,3.0,pi):')[0])
from scipy.optimize import minimize_scalar
def N(rho,V):
    K=np.linspace(rho*rho+V+.3,rho*rho+V+14,600); Kp=K+.5+np.sqrt(K)/2
    return min((8/15*Kp**2.5/(K-rho*rho-V)).min(), 4/3*(rho+sqrt(12*V)/4+1)**3)
for l in (2.8,2.9,3.0,3.1,pi):
    r=sin(l/2)/(l/2);g=sqrt(4-l*l/6);V=l*l/12
    s1=brentq(lambda x:Fz(x,l),1.5,5) if Fz(5,l)<0 else 5
    S=np.linspace(1.5,pi+l,1500);b=np.array([B(s,l) for s in S]);m=np.minimum.accumulate(b[::-1])[::-1]
    h=width(l,pi)(S); i=np.max(np.nonzero((S<=min(s1,pi))&(2*h<m))[0])
    def parts(lm):
        f=np.maximum(1-lm*b[i:],0)**2/b[i:]**2/8; near=np.sum((f[1:]+f[:-1])/2)*(S[1]-S[0])
        far=0
        if lm<1/g:
            R=np.linspace(g,1/lm,81); F=(1-lm*R)**2/(16*R*R); NN=np.array([N(x,V) for x in R])
            far=np.sum((NN[1:]+NN[:-1])/2*(F[:-1]-F[1:]))
        return C(lm*r,1),near,far
    res=minimize_scalar(lambda lm:sum(parts(lm)),bounds=(1/g-.05,1/g),method='bounded',options={'xatol':3e-4})
    lm=res.x; c,n_,f_=parts(lm)
    print(f"l={l:.3f} sig*={S[i]:.3f} lam={lm:.4f}(1/g={1/g:.4f}) main={c:.5f} near={n_:.5f} far={f_:.5f} const={1/(c+n_+f_):.4f} [lam=1/g: {1/sum(parts(1/g)):.4f}] min lamB={lm*b[i:].min():.3f} N(g)={N(g,V):.1f}",flush=True)
