exec(open('shell.py').read().split('import itertools')[0])
import time; t0=time.time()
for l in (.43,.435,.44,.445,.45):
    res=[(bound(l,t1,t2),t1,t2) for t1,t2 in ((1.8,2.3),(1.9,2.3),(1.7,2.3))]
    B,t1,t2=min(res); print(f"l={l} shell [{t1},{t2}] rep={B:.5f} main={c(l):.5f} 1/c={1/(c(l)+B):.4f}",flush=True)
    if time.time()-t0>60: break
