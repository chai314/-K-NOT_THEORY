"""Numerical illustration, not part of the proof (Lemmas "order" and "straight steps" in arc_index_bound.tex).
Builds the shifted halved polygons with the shift rule of the paper, all their crossings, and the heights for 16 values of c.
Counts crossings in wrong order. The mean over the random signs must be at most N/2 + h/4 for each halved polygon and view.
Usage: python3 check_order.py [file with lines: name arc_index word] [number of sign choices]"""
import math, os, random, sys
V = [(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
sgn = lambda x: (x > 0) - (x < 0)
random.seed(5)

def setup(word, par, A):
    x = ['ewnsud'.index(c) for c in word]; x = x[par:] + x[:par]; L = len(x)
    p = (0,0,0); pts = [p]
    for c in x: p = tuple(a+b for a, b in zip(p, V[c])); pts.append(p)
    mid = [sum(q[j] for q in pts[:-1])//L for j in range(3)]
    pts = [tuple(q[j]-mid[j] for j in range(3)) for q in pts]
    X, Y = (A+1) % 3, (A+2) % 3
    P = [(q[X], q[Y], q[A]) for q in pts[:-1:2]]; n = len(P)
    S = [tuple(P[(i+1) % n][j]-P[i][j] for j in range(3)) for i in range(n)]
    ver = [s[:2] == (0,0) for s in S]
    # vertices under/over the middle of a straight step: under[p] = direction of a straight step with middle p
    midd = {}
    for i in range(n):
        if not ver[i] and max(map(abs, S[i])) == 2: midd[tuple(P[i][j]+S[i][j]//2 for j in range(3))] = 0 if S[i][0] else 1
    # columns: (vertices, step before, step after)
    cols = []; st = next(i for i in range(n) if not ver[i-1])
    for q in range(n):
        i = (st+q) % n
        if ver[i-1]: continue
        vs = [i]
        while ver[vs[-1]]: vs.append((vs[-1]+1) % n)
        cols.append(vs)
    # hooks c,a,a,-c with c vertical, centred at a vertex of the halved polygon
    h = sum(1 for i in range(0, L, 2) if x[i-1] == x[i] and x[i-2] ^ 1 == x[(i+1) % L] and x[i-2]//2 == A and x[i]//2 != A)
    return P, S, ver, midd, cols, h

def phi(r, straight): return 0 if r == 1 or straight else (.5 if r == -1 else .25)

def shifts(P, S, midd, cols):
    n = len(P); M = 1000.; assert max(abs(v) for p in P for v in p[:2])**2 < M/2
    sh = [None]*n
    for vs in cols:
        i, j = vs[0], vs[-1]; out = [(tuple(-a for a in S[i-1]), P[i]), (S[j], P[j])]; val = []
        for k in (0, 1):                                    # k-component; straight steps parallel to the other axis matter
            s1, s2 = sgn(out[0][0][k]), sgn(out[1][0][k])
            if s1*s2 == -1:                                 # opposite sides: take the cheaper sign
                cost = {}
                for sign in (1, -1):                        # the step whose side is -sign may cross
                    o, p = out[0] if s1 == -sign else out[1]; q = 0; stg = abs(o[k]) == 2
                    if midd.get((p[0], p[1], p[2]-1)) == 1-k: q += phi(o[2], stg)
                    if midd.get((p[0], p[1], p[2]+1)) == 1-k: q += phi(-o[2], stg)
                    cost[sign] = q
                sign = min((1, -1), key=lambda t: cost[t])
            elif s1 or s2: sign = s1 or s2                  # one-sided
            else: sign = random.choice((1, -1))             # both steps parallel to the other axis
            val.append(sign*(2-P[i][1-k]**2/M) + 1e-5*random.random())
        for v in vs: sh[v] = val
    return sh

def count(P, S, ver, sh, eps=1e-9, N=16):
    n = len(P); hor = [i for i in range(n) if not ver[i]]
    H = [(P[i][0]+eps*sh[i][0], P[i][1]+eps*sh[i][1]) for i in range(n)]
    D = {i: tuple(S[i][k]+eps*(sh[(i+1) % n][k]-sh[i][k]) for k in (0,1)) for i in hor}
    ang = {i: math.atan2(D[i][1], D[i][0])/math.pi for i in hor}
    kap = {i: (P[i][2]+S[i][2]/2)/2 for i in hor}; strt = lambda i: max(map(abs, S[i])) == 2
    bad = 0.; other = 0
    for a in range(len(hor)):
        for b in range(a):
            i, j = hor[a], hor[b]; i2, j2 = (i+1) % n, (j+1) % n
            if max(abs(P[i][k]*2+S[i][k]-P[j][k]*2-S[j][k]) for k in (0,1)) > 4: continue
            if sh[i2] is sh[j] or sh[j2] is sh[i]: continue  # common column
            d, e = D[i], D[j]; w = tuple((P[j][k]-P[i][k])+eps*(sh[j][k]-sh[i][k]) for k in (0,1))
            det = S[i][0]*S[j][1]-S[i][1]*S[j][0]
            if det == 0:                                     # parallel: exact first-order test on the overlap
                if S[i][0]*(P[j][1]-P[i][1])-S[i][1]*(P[j][0]-P[i][0]): continue
                k = 0 if S[i][0] else 1
                if S[i][0] and S[i][1]:                      # same diagonal, levels differ by 2 or more: never bad
                    continue
                f = lambda m, t: sh[m][1-k]+(t-P[m][k])/S[m][k]*(sh[(m+1) % n][1-k]-sh[m][1-k])
                lo = max(min(P[i][k], P[i2][k]), min(P[j][k], P[j2][k])); hi = min(max(P[i][k], P[i2][k]), max(P[j][k], P[j2][k]))
                if lo >= hi: continue
                f0, f1 = f(i, lo)-f(j, lo), f(i, hi)-f(j, hi)
                if f0*f1 >= 0: continue
                t = lo+(hi-lo)*f0/(f0-f1); zi = P[i][2]+(t-P[i][k])/S[i][k]*S[i][2]; zj = P[j][2]+(t-P[j][k])/S[j][k]*S[j][2]
            else:
                det = d[0]*e[1]-d[1]*e[0]; u = (w[0]*e[1]-w[1]*e[0])/det; v = (w[0]*d[1]-w[1]*d[0])/det
                if not (0 < u < 1 and 0 < v < 1): continue
                zi, zj = P[i][2]+u*S[i][2], P[j][2]+v*S[j][2]
            assert abs(zi-zj) > .4
            lo, hi = (i, j) if zi < zj else (j, i); dk = kap[hi]-kap[lo]
            if dk >= 1: continue
            for s in (1, -1):
                dl = s*(ang[hi]-ang[lo])
                for m in range(N):                           # position of the lower height in its window
                    y = (m+.5)/N; ht = y+dl-dk; ht = ht-math.floor(ht)+dk
                    if ht < y:
                        assert ht > y-1
                        if strt(lo) or strt(hi): bad += 1/N
                        else: other += 1
    return bad, other

def main():
    f = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), 'polygons.txt')
    R = int(sys.argv[2]) if len(sys.argv) > 2 else 30
    views = other = hooks = 0; mean_ex = min_ex = -99.; ratio = 0.
    for line in open(f):
        name, al, word = line.split()
        for par in (0, 1):
            for A in range(3):
                P, S, ver, midd, cols, h = setup(word, par, A); N = len(midd); q = []
                for _ in range(R):
                    b, o = count(P, S, ver, shifts(P, S, midd, cols)); q.append(b); other += o
                views += 1; hooks += h; bound = N/2+h/4
                mean_ex = max(mean_ex, sum(q)/R-bound); min_ex = max(min_ex, min(q)-bound)
                if N: ratio = max(ratio, sum(q)/R/N)
    print(views, 'views,', hooks, 'hooks; wrong orders between diagonal steps:', other)
    print('largest value of (mean - bound):', round(mean_ex, 3), '; of (best choice - bound):', round(min_ex, 3), '; largest mean per straight step:', round(ratio, 3))
    assert other == 0 and min_ex <= 1e-9
if __name__ == '__main__': main()
