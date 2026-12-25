exec(open('ap.py').read().split('for lam in')[0])
import numpy as np
rs=[]
for rr in np.linspace(.11,.99,441):
    h=sqrt(rr-rr*rr); s=np.linspace(pi,3*pi,3000)
    if np.sqrt((2*rr*np.sin(s/(2*sqrt(rr))))**2+(h*s/sqrt(rr))**2).min()>=2: rs.append(rr)
print("admissible r",min(rs),max(rs))
rs=rs[::4]+[max(rs)]
def cost(rr,l,lam):
    h=sqrt(rr-rr*rr);c=sqrt(rr);w=1/c;a=rr/c;b=h/c;sc=sin(w*l/2)/(w*l/2)
    m=sqrt((a*sc)**2+b*b);return C(lam*m,abs(a*sc*w)/m)
for l in [2,2.5,3,3.5,4,4.5,5,6]:
    out=[]
    for lam in [.5,.56,.6]:
        v,rr=max((cost(rr,l,lam),rr) for rr in rs); out.append((lam,round(v,4),round(rr,3)))
    print(l,out)
rr=0.8618;h=sqrt(rr-rr*rr);c=sqrt(rr);sc=sin(1.5/c)/(1.5/c);m=sqrt(rr*sc*sc+h*h/rr);q=rr/c*sc/c/m
g=np.random.default_rng(0);N=4000000;a=g.random(N);b=g.random(N)*pi/2
print("MC",np.maximum(.6006*m*a,q*np.cos(b)/(pi*np.sqrt(1-a*a))).mean(),cost(rr,3,.6006),"m q",m,q)
