exec(open('pay.py').read())
l=float(sys.argv[1]); lam=float(sys.argv[2]); rng=np.random.default_rng(int(sys.argv[3]))
sigs=[2.8,3.0,3.2,3.4,3.8,4.2,4.8,5.6]; res=[]
for s in sigs:
    s=round(s/h)*h
    v,n=solve('near',l,s,lam,rng,float(sys.argv[4])); res.append((s,v)); print(f"l={l} lam={lam} sigma={s:.2f} Pmax={v:.5f} starts={n}",flush=True)
r=np.sin(l/2)/(l/2)
def Bv(s):
    if s<=np.pi: return 2*r*np.sin(s/2)
    return np.sqrt(4-l*l/6-2/l**2*((l+np.pi-s)**2-2+2*np.cos(l+np.pi-s))) if s<np.pi+l else np.sqrt(4-l*l/6)
S=np.linspace(2.8,np.pi+l,2000); Ph=np.array([max(1/Bv(s)-lam,0)**2 for s in S])
Pv=np.interp(S,[a for a,b in res],[b for a,b in res])
print(f"TOTAL l={l} lam={lam}: integral from 2.8: true-P {2/(4*np.pi)*np.trapezoid(Pv,S):.5f}  Phi {np.trapezoid(Ph,S)/8:.5f}")
