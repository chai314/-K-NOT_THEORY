exec(open('repair_lp.py').read().split('for l in')[0].replace("return vol@W, worst","return vol@W, worst, W, edges"))
for l in (.435,.445):
    v,w,W,e=lp(l,nb=40,nr=40,npsi=30)
    print(l,v,w,"crude",crude(l))
    for j in np.nonzero(W>1e-9)[0]: print(f"  t in [{e[j]:.3f},{e[j+1]:.3f}] W={W[j]:.3e}")
