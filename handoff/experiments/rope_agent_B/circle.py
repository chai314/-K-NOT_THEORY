import numpy as np
from scipy.integrate import quad
def th(s,n): return (np.arctan2(np.sin(s),n*np.cos(s))-np.arctan2(np.sin(s%(2*np.pi)),np.cos(s%(2*np.pi)))) + s
def inner(n,ell,mu,M=20000):
    q=np.sqrt(1-n*n)
    # phase average over s in [-pi/2,pi/2), grid refined near spike s=0
    u=(np.arange(M)+.5)/M*2-1
    w=max(3*n,1e-9); A=np.arcsinh(np.pi/2/w)
    s=w*np.sinh(A*u); ds=w*np.cosh(A*u)*A*2/M
    def T(x): return (th(x,n))/np.pi
    t=T(s+ell/2)-T(s-ell/2)
    h=mu*np.sin(ell)*q*np.abs(np.cos(s))
    return np.sum(np.maximum(h,np.abs(t))*ds)/np.pi/ell
def cost(ell,mu):
    return quad(lambda x: inner(x*x,ell,mu)*2*x,0,1,limit=200,epsabs=1e-10,points=[np.sqrt(ell)])[0]
# fine value c0
phi=lambda t:(lambda g:np.sqrt(1-g*g)+g*np.arcsin(g))(np.pi/4*np.sin(2*t))
c0=2/np.pi**2*quad(phi,0,np.pi/2)[0]
print("c0",c0,1/c0, "small ell check",cost(1e-3,.5))
for ell in [.05,.1,.2,.4,.6,.8,1.2]:
    a=cost(ell,.5); b=cost(ell,.5/np.cos(ell/2))
    print(ell,"mu=.5: gain/ell2",(c0-a)/ell**2,"| mu with sagitta:",b,1/b,(c0-b)/ell**2)
