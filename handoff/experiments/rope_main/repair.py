# alpha <= int max(lam|z'|,|theta'|) + sum_{crossings, gap g} (max(d,1-d) - lam g)_+ .
# mean # crossings per ds (unordered pairs) = (1/4pi) int ds' |<T1xT2,r>|/r^2  (ordered integral = both v and -v)
import numpy as np
from math import pi
def c(lam):   # mean of max(lam*a, cosb/(pi sqrt(1-a^2)))
    n=1500;t=(np.arange(n)+.5)/n*pi/2;b=(np.arange(n)+.5)/n*pi/2
    T,B=np.meshgrid(t,b)
    return (2/pi)*np.mean(np.maximum(lam*np.sin(T)*np.cos(T),np.cos(B)/pi))*(pi/2)**2
phi=np.linspace(0,pi/2,4001)
def w(r,lam): return np.max(np.sin(phi)*np.maximum(1-phi/pi-lam*r,0))/r**2/(4*pi)
def Q(lam,M):
    if lam>=.5: return 0
    r=np.linspace(2,1/lam,400);f=np.array([w(x,lam) for x in r])
    return f[0]*M(2)+np.sum((f[1:]+f[:-1])/2*np.diff(M(r)))
vol=lambda r:(4/3)*(r+1)**3-2*np.asarray(r)      # crude: tube volume in a ball, minus own strand
six=lambda r:6*2*np.sqrt(np.maximum(np.asarray(r)**2-4,0)) # heuristic: six straight strands touching
print('check 1/c(1/2)',1/c(.5))
for name,M in(('volume bound',vol),('six straight strands (heuristic)',six)):
    best=min(((c(l)+Q(l,M)),l) for l in np.arange(.2,.5001,.005))
    print(name,'constant',round(1/best[0],4),'lambda',round(best[1],3),'cost part',round(c(best[1]),4),'repair',round(best[0]-c(best[1]),5))
