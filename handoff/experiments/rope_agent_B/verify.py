# Interval-arithmetic check of the numbers in proof.tex. Needs mpmath. Prints True four times.
from mpmath import iv
iv.dps = 25
l = iv.mpf(14)/5; h = l/2; S = iv.mpf(27)/10; pi = iv.pi
r = iv.sin(h)/h
g2 = 4 - l*l/6; lam = 1/iv.sqrt(g2)
# (1) F(sigma*) > 0
m = S + l - pi
F = r*r*iv.sin(S) - (m**3/6 - m + iv.sin(m))/l**2
print("F =", F, F.a > 0)
# (2) 2 w < least gap
def B1(s): return 2*r*iv.sin(s/2)
def B2(s):
    n = l + pi - s
    return iv.sqrt(g2 - (2/l**2)*(n*n - 2 + 2*iv.cos(n)))
w = r*S*S/8
least = min(B1(S).a, B2(pi).a)
print("2w =", 2*w, "least gap >=", least, (2*w).b < least)
# (3) repair term: left Riemann sums of decreasing functions are upper bounds
def left(f, a, b, N=4000):
    d = (b - a)/N; tot = iv.mpf(0)
    for i in range(N):
        e = 1/f(a + i*d) - lam
        if e.b > 0: tot += iv.mpf(e.b)**2
    return tot*d
rep = (left(B1, S, pi) + left(B2, pi, pi + l))/8
target = 5/iv.mpf(14) - rep
print("repair <=", rep.b, " target for window cost:", target.a, rep.b < 0.0016)
# (4) window cost. C(x,q) = (q/pi)(1 + sum_k d_k w_k G^(2k)), G = lam x pi/(2q) <= 1
N = 60
coef = []; wk = iv.mpf(1)
for k in range(1, N+1):
    prev = wk; wk = prev*(2*k-1)/(2*k)
    coef.append(prev/((2*k-1)*2*k)*wk)
def Cser(x, q):
    G = lam*x*pi/(2*q); G2 = G*G
    assert G.b <= 1
    s = iv.mpf(1); p = iv.mpf(1)
    for c in coef:
        p *= G2; s += c*p
    # tail: d_k w_k <= 1/(2k(2k-1)), sum over k>N <= 1/(4N); also <= geometric
    t = 1/iv.mpf(4*N)
    if G2.b < 1: t = min(t.b, (p*G2/(1 - G2)).b*coef[-1].b)
    return q/pi*(s + iv.mpf([0, iv.mpf(t).b]))
def C(x, q):
    q0 = lam*x*pi/2
    if q.b >= q0.b: return Cser(x, q)
    # q below q0: C is convex in q, C(x,0) = lam x/2
    c0 = lam*x/2
    theta = q/q0
    return c0 + theta*(Cser(x, iv.mpf(q0.b)) - c0)
def X(f): return 1 - (f - 2*iv.sin(f/2))/l
def Y(f): return 2*iv.sin(f/2)/l
def bound(a, b):   # upper bound for H on [a,b]: X decreases, Y/X increases
    x = X(a); q = Y(b)/X(b)
    return C(iv.mpf(x.b), iv.mpf(q.b)).b
todo = [(iv.mpf(0), l)]; count = 0; worst = 0; ok = True
while todo:
    a, b = todo.pop(); count += 1
    v = bound(a, b)
    if v < target.a:
        worst = max(worst, v); continue
    if (b - a).b < 1e-7 or count > 20000: ok = False; break
    c = iv.mpf(((a + b)/2).a); todo += [(a, c), (c, b)]
print("circle cost", C(r, iv.mpf(1)), "intervals", count, "max bound", worst, ok)
