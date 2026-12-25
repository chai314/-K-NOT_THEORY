exec(open('repair_lp.py').read().split('def lp')[0])
s=np.sqrt((np.arange(150)+.5)/150); al=(np.arange(720)+.5)/720*2*pi
S,A=np.meshgrid(s,al,indexing='ij'); S=S.ravel(); SA=S*np.sin(A.ravel())
def bound(l,t1,t2):
    R=1/l; worst=0
    for rho in np.linspace(2,R,26)[:-1]:
        G=M(l*rho)/(4*pi*rho*rho)
        for psi in np.linspace(.04,pi/2,25):
            t2_=rho*rho+S*S+2*rho*SA*np.sin(psi)
            ok=(t2_>=t1*t1)&(t2_<=t2*t2)
            v=(ok.sum()-abs(SA[ok].sum()))*pi/len(S)
            if v<=0: return 9.
            worst=max(worst,G*np.sin(psi)/v)
    return worst*4*pi/3*(t2**3-t1**3)
import itertools,time
t0=time.time()
for l in ():
    res=[]
    for t1 in (1.0,1.5,1.8,2.0):
        for t2 in (2.3,2.4,2.6,2.85,3.2):
            res.append((bound(l,t1,t2),t1,t2))
            if time.time()-t0>50: break
        if time.time()-t0>50: break
    for B,t1,t2 in sorted(res)[:6]: print(f"l={l} shell [{t1},{t2}] rep={B:.5f} crude={crude(l):.5f} 1/c={1/(c(l)+B):.4f}")
