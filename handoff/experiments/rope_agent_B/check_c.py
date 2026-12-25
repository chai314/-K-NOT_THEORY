# rigorous-style upper bound for c(0.46) via midpoint rule on a concave/convex-free crude check, plus Lipschitz error
import numpy as np
lam=.46
t=(np.arange(2000000)+.5)/2000000*np.pi/2
g=lam*np.pi/2*np.sin(2*t); v=2/np.pi**2*np.sum(np.sqrt(1-g*g)+g*np.arcsin(g))*(np.pi/2)/len(t)
M=8/15*(5/3)**2.5*1.5*((2+.08/.46)**2+.5*(2+.08/.46)+.5)**1.5
e=.04; print(v, M, v+M*e*e/16, 1/(v+M*e*e/16))
