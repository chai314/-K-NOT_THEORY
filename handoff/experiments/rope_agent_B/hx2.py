exec(open('hx.py').read().split('for l in [2')[0])
for l,lam in [(3,.6006),(3.14,.6006),(3.2,.617),(3.2,.63),(3.35,.62),(3.5,.63)]:
    v,rr=max((cost(rr,l,lam),rr) for rr in [.11,.15,.2,.3,.4,.5,.6,.7,.75,.8,.83,.85,.86,.862])
    r=sin(l/2)/(l/2)
    print(l,lam,"worst helix",round(float(v),4),rr,"circle",round(C(lam*r,1),4),"straight",lam/2,"1/pi",round(1/pi,4))
