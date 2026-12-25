from lplong import *
from math import pi
print('limit',1/pi)
for l in(4.6,5.0,5.5,6.0,6.6,7.2):
    print('l',l,[(lam,(lambda v:None if v is None else round(v,4))(lp(l,lam)[0])) for lam in(.52,.53,.54,.55,.57)],flush=True)
