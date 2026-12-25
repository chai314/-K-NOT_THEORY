exec(open('pay.py').read())
from math import pi,sqrt
def N(rho,V):
    K=np.linspace(rho*rho+V+.3,rho*rho+V+14,600); Kp=K+.5+np.sqrt(K)/2
    return (8/15*Kp**2.5/(K-rho*rho-V)).min()
l=float(sys.argv[1]); rng=np.random.default_rng(7)
for lam in [float(a) for a in sys.argv[2:]]:
    R=np.r_[np.linspace(1.5,1/lam-.02,6),1/lam]; G=[]
    for x in R[:-1]:
        v,n=solve('far',l,x,lam,rng,9); G.append(v); print(f"  lam={lam} rho={x:.3f} Pmax={v:.5f} starts={n}",flush=True)
    G=np.r_[np.maximum.accumulate(G[::-1])[::-1],0]
    Nv=np.array([N(x,l*l/12) for x in R])
    # all rope below rho=1.5 counted with the value at 1.5
    far=(Nv[0]*G[0]*0+np.sum(Nv[1:]*(G[:-1]-G[1:])))/(4*pi)
    print(f"FAR l={l} lam={lam}: payment <= {far:.5f} (N={Nv[0]:.1f}..{Nv[-1]:.1f})",flush=True)
