from scipy.integrate import quad
from scipy.optimize import minimize_scalar
exec(open('repair.py').read().split('def tot')[0].split('def M')[0])
M=lambda t: 4/3*(t+1)**3
def tot(e):
    lam=.5-e; R=2+2*e/lam
    f=lambda r:(2*e-lam*(r-2))**2/r**2
    df=lambda r: 2*lam*(2*e-lam*(r-2))/r**2 + 2*(2*e-lam*(r-2))**2/r**3
    return c(lam)+quad(lambda r:df(r)*M(r),2,R)[0]/16
o=minimize_scalar(tot,bounds=(.005,.1),method='bounded')
e=o.x; print(e,o.fun,1/o.fun, c(.5-e), o.fun-c(.5-e))
for e in [.04,.045]: print(e,tot(e),1/tot(e),c(.5-e))
