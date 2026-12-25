from gr import *
import sys
for a in sys.argv[1:]:
    d,k,l,sd,H=a.split(','); run(int(d),int(k),float(l),.53,T=36,H=float(H),seed=int(sd))
