import numpy as np
from math import pi,sin,sqrt
from scipy.integrate import quad
def f(x,y=1.0):   # mean over v of max(x*|a|, y*|cos b|/(pi sqrt(1-a^2)))
    def I(t):
        g=pi*x/y*np.sin(t)*np.cos(t)
        return sqrt(1-g*g)+g*np.arcsin(g) if g<1 else g*pi/2
    return y*2/pi**2*quad(I,0,pi/2,limit=200,epsabs=1e-13)[0]
def vals(l):
    V=l*l/12; lam0=1/sqrt(4-2*V); rho=sin(l/2)/(l/2); B=rho if l<=pi else 2/l
    return V,lam0,rho,B
def cost(l,lam):
    V,lam0,rho,B=vals(l)
    return max(f(lam*rho,B/rho),f(lam,B))
def repair(l,lam):
    V,lam0,rho,B=vals(l); g0=1/lam0
    if lam>=lam0: return 0
    g=lambda r:(1-lam*r)**2/(16*r*r)
    N=lambda r:4/3*(r+l/4+1)**3
    return g(g0)*N(g0)+quad(lambda r:g(r)*4*(r+l/4+1)**2,g0,1/lam)[0]
from scipy.optimize import minimize_scalar
for l in (1,2,2.5,3,pi,3.2,3.3,3.4,3.5,3.6):
    V,lam0,rho,B=vals(l)
    r=minimize_scalar(lambda L:cost(l,L)+repair(l,L),bounds=(lam0-.1,lam0),method='bounded',options={'xatol':1e-6})
    print(f"l={l:.4f} lam0={lam0:.4f} rho={rho:.4f} lam0*rho={lam0*rho:.4f} f(lam*m=rho)={f(lam0*rho,B/rho):.5f} f(m=1)={f(lam0,B):.5f} const={1/cost(l,lam0):.4f} | repair: lam={r.x:.4f} const={1/r.fun:.4f}")
