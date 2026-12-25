# random/optimised windows: check m>=rho and m*q<=rho (box, l<=pi)
import numpy as np
from scipy.optimize import minimize
rng=np.random.default_rng(0)
def path(p,n):   # unit tangent on S^2 with speed <=1: rotate frame, n pieces
    T=np.array([1.,0,0]); Ts=[T]
    for w in p: 
        w=w-(w@T)*T; k=np.linalg.norm(w)
        if k>1: w=w/k; k=1
        h=L/n
        if k>0: T=T*np.cos(k*h)+w/k*np.sin(k*h); T/=np.linalg.norm(T)
        Ts.append(T)
    return np.array(Ts)
def stats(p,n):
    Ts=path(p.reshape(n,3),n); M=((Ts[:-1]+Ts[1:])/2).mean(0); m=np.linalg.norm(M); D=(Ts[-1]-Ts[0])/L
    return m, np.linalg.norm(D-(D@M)/m**2*M)/m, np.linalg.norm(D)
for L in (1.0,2.0,3.0):
    rho=np.sin(L/2)/(L/2); n=24; worst=0; 
    for t in range(6):
        r=minimize(lambda p:-(lambda m,q,d:m*q)(*stats(p,n)),rng.normal(size=3*n),method='L-BFGS-B',options={'maxiter':60,'maxfun':6000})
        m,q,d=stats(r.x,n); worst=max(worst,m*q)
    print(f"l={L} rho={rho:.5f} max m*q found {worst:.5f}")
