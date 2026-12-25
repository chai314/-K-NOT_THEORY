import numpy as np
exec(open('ex.py').read().split('run("circle"')[0])
t=np.linspace(0,2*np.pi,200,endpoint=False); o=0*t
A=2*np.stack([np.cos(t),np.sin(t),o],1)/1; B=np.stack([2+2*np.cos(t),o,2*np.sin(t)],1)
X=[A,B]; X=normalise(X); run("hopf",X,tl=20)
