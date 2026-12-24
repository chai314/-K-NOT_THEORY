"""Numerical illustration, not part of the proof: cube counts of length_volume.tex on lattice polygons.
Usage: python3 check_cubes.py FILE STEP   (FILE: lines "name number word"; every STEP-th line is used)
S = split cubes, cells, sum of boundary vertices; averaged over random shifts"""
import random,math,sys
V={'e':(1,0,0),'w':(-1,0,0),'n':(0,1,0),'s':(0,-1,0),'u':(0,0,1),'d':(0,0,-1)}
random.seed(3)
def build(word,shift,m):
    p=(0,0,0);K=[]
    for c in word:K.append(p);p=tuple(a+b for a,b in zip(p,V[c]))
    K=[tuple(a+b for a,b in zip(q,shift)) for q in K];s=2**m
    lo=[min(q[j] for q in K)//s*s for j in range(3)]
    cur={tuple(lo[j]+s*b[j] for j in range(3)) for b in [(i,j,k) for i in(0,1) for j in(0,1) for k in(0,1)]}
    leaves=[];S=0
    while s>=1:
        nxt=set();hit=set()
        if s>1:
            for q in K:                                   # cubes whose closed box contains q
                opt=[[q[j]//s*s]+([q[j]-s] if q[j]%s==0 else []) for j in range(3)]
                hit|={(a,b,c) for a in opt[0] for b in opt[1] for c in opt[2]}
        for Q in cur:
            if s>1 and Q in hit:
                S+=1;h=s//2;nxt|={(Q[0]+h*i,Q[1]+h*j,Q[2]+h*k) for i in(0,1) for j in(0,1) for k in(0,1)}
            else:leaves.append((Q,s))
        cur=nxt;s//=2
    return leaves,S,lo,2**(m+1)
def stats(word,shift,m,full):
    lv,S,lo,B=build(word,shift,m)
    if not full:return S,None,None
    vs={tuple(Q[j]+s*b[j] for j in range(3)) for Q,s in lv for b in [(i,j,k) for i in(0,1) for j in(0,1) for k in(0,1)]}
    tot=0
    bys={}
    for Q,s in lv:bys.setdefault(s,set()).add(Q)
    for v in vs:
        for s,q in bys.items():
            opt=[[v[j]//s*s]+([v[j]-s] if v[j]%s==0 else []) for j in range(3)]
            tot+=sum((a,b,c) in q for a in opt[0] for b in opt[1] for c in opt[2])
        if any(v[j] in(lo[j],lo[j]+B) for j in range(3)):tot+=1      # outer cell
    cells=len(lv)+1
    return S,tot,cells
f=sys.argv[1];rows=[l.split() for l in open(f)][::int(sys.argv[2])];w1=w2=w3=0
for nm,a,w in rows:
    L=len(w);m=math.ceil(math.log2(L));Ss=[];T=[]
    for t in range(12):
        sh=tuple(random.randrange(2**m) for _ in range(3));S,tot,cells=stats(w,sh,m,t<3);Ss.append(S)
        if tot is not None:
            assert cells==9+7*S and tot<=90+98*S,(nm,S,tot,cells);T.append((2*tot-9*cells)/L);w3=max(w3,(tot-90)/S)
    b=sum((1+2.0**-k)**3+L*2.0**-k*(1+2.0**-k)**2 for k in range(1,m+1))
    w1=max(w1,sum(Ss)/12/b);w2=max(w2,min(T))
print(f.split('/')[-1],len(rows),'polygons; mean S / bound <=',round(w1,3),'; largest increment of vertex sum per split',round(w3,2),'(allowed 98); tetrahedra per edge',round(w2,1))
