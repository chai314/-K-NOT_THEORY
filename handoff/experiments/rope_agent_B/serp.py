# serpentine of unit semicircles (length pi per half period), transversally scaled by s; Gamma stays within 1-s, mu=1/(2s)
import numpy as np
u=np.linspace(0,np.pi,4001); x=1-np.cos(u); y=np.sin(u)
i=np.arange(6000)+.5; vz=i/6000; ph=i*np.pi*(3-5**.5); V=np.stack([np.sqrt(1-vz*vz)*np.cos(ph),np.sqrt(1-vz*vz)*np.sin(ph),vz],1)
def cost(s):
    X=np.stack([np.r_[x,x[1:]+2],s*np.r_[y,-y[1:]],0*np.r_[u,u[1:]]],1)   # one full period
    d=np.diff(X,axis=0); d=np.vstack([d,d[:1]])
    tot=0
    for v in V:
        e1=np.cross(v,[1,0,0]); e1/=np.linalg.norm(e1); e2=np.cross(v,e1)
        a=np.arctan2(d@e2,d@e1)/np.pi; t=np.abs((np.diff(a)+1)%2-1)
        z=d@v; tot+=np.maximum(t,np.abs(z[:-1]+z[1:])/2/(2*s)).sum()
    return tot/len(V)/(2*np.pi)
for s in [1,.95,.9,.8,.7,.6,.5]: print(s,cost(s))
