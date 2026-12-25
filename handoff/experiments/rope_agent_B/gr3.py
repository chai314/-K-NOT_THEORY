import gr,sys
for a in sys.argv[1:]:
    d,k,l,sd,H,lam=a.split(','); gr.run(int(d),int(k),float(l),float(lam),T=36,H=float(H),seed=int(sd))
