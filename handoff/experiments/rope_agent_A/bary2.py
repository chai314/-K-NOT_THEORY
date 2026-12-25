exec(open('bary.py').read().split('from scipy.optimize')[0])
from scipy.optimize import minimize_scalar
from math import asin
def cost(l,lam):   # sup over windows: max over k=|M'| of F(rho,k), F(mmax(k),k)
    V,lam0,rho,B=vals(l)
    F=lambda m,k: f(lam*m,k/m)
    mm=lambda k:1-2*(asin(min(1,k*l/2))-k*l/2)/l
    e2=max(F(mm(k),k) for k in np.linspace(1e-4,B,81))
    return F(rho,B),e2
for l in (2,3,3.1416,3.2,3.25,3.3,3.4,3.5):
    V,lam0,rho,B=vals(l)
    a,b=cost(l,lam0)
    obj=lambda L:max(cost(l,L))+repair(l,L)
    r=minimize_scalar(obj,bounds=(lam0-.06,lam0),method='bounded',options={'xatol':2e-4})
    print(f"l={l:.4f} circle={a:.5f} straightish={b:.5f} const={1/max(a,b):.4f} | +repair lam={r.x:.4f} const={1/min(r.fun,obj(lam0)):.4f}",flush=True)
