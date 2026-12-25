import numpy as np
from scipy.integrate import quad
Phi=lambda g: np.sqrt(1-g*g)+g*np.arcsin(g)
c=lambda lam: 2/np.pi**2*quad(lambda t:Phi(lam*np.pi/2*np.sin(2*t)),0,np.pi/2,epsabs=1e-13)[0]
def M(rho): return 8/15*(5/3)**2.5/(2/3)*(rho**2+.5*rho+.5)**1.5
def tot(e,Mf=M):
    lam=.5-e; return c(lam)+Mf(2+2*e/lam)*e*e/16
es=np.linspace(0,.08,8001); v=[tot(e) for e in es]; i=int(np.argmin(v))
print("c0",c(.5),1/c(.5),"best eps",es[i],"c",v[i],"const",1/v[i],"M",M(2+2*es[i]/(.5-es[i])),"c(lam)",c(.5-es[i]))
for e in [.03,.035,.04,.045]:
    lam=.5-e; print(e,c(lam),M(2+2*e/lam),tot(e),1/tot(e))
