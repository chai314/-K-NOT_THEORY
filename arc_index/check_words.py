"""Finite computation for the bound 29*arc_index <= 9*Len  (Lemma "all words" in arc_index_bound.tex).

Claim: for every closed lattice polygon without consecutive edges a,b,-a :  12*T + 5*C + 3*h <= 25*L, h = number of hooks c,a,a,-c.
T is the sum, over the two halved polygons and the three views, of the joint costs max(|dk|, |t|).
Every term depends on at most 6 consecutive edges. So the claim is a statement about closed walks in a
finite graph: vertices = words of 5 edges, arcs = words of 6 edges. We compute an integer potential d with
d(end) >= d(start) + weight for every arc. Its existence shows that no closed walk has positive weight.
Integer arithmetic only.  Usage: python3 check_words.py
"""
import itertools, os
V = [(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]      # e w n s u d ; c^1 is the opposite of c
add = lambda a, b: tuple(x + y for x, y in zip(a, b))

def allowed(w):
    if any(w[i] ^ 1 == w[i+1] for i in range(len(w)-1)): return False
    if any(w[i] ^ 1 == w[i+2] for i in range(len(w)-2)): return False
    p = (0,0,0); seen = {p}
    for c in w:
        p = add(p, V[c])
        if p in seen: return False
        seen.add(p)
    return True

ANG = {(1,0):0,(1,1):1,(0,1):2,(-1,1):3,(-1,0):4,(-1,-1):5,(0,-1):6,(1,-1):7}   # direction, units 1/4 half-turn
sgn = lambda x: (x > 0) - (x < 0)
def view(s, A): return (sgn(s[(A+1) % 3]), sgn(s[(A+2) % 3])), s[A]
def turn(p, q):
    d = (ANG[q] - ANG[p]) % 8
    return min(d, 8 - d)                                       # |t| in units 1/4 half-turn

def cost4(a, b, c, A):
    """4 * cost charged to step b with neighbours a, c in view A: the joint a|b if both are not vertical,
    and the part of the joint that belongs to b if b is vertical."""
    (pa, ra), (pb, rb), (pc, rc) = view(a, A), view(b, A), view(c, A)
    va, vb, vc = pa == (0,0), pb == (0,0), pc == (0,0)
    if not vb: return 0 if va else max(abs(ra + rb), turn(pa, pb))
    if not va and not vc: return max(abs(ra + 2*rb + rc), turn(pa, pc))
    s = sgn(rb); return 2*abs(rb) + (0 if va else s*ra) + (0 if vc else s*rc)

def step_cost(w):                                              # w = 6 edges = 3 steps; sum over the three views
    a, b, c = (add(V[w[i]], V[w[i+1]]) for i in (0, 2, 4))
    return sum(cost4(a, b, c, A) for A in range(3))

hook = lambda x: x[2] == x[3] and x[1] ^ 1 == x[4]

def main():
    W = [w for w in itertools.product(range(6), repeat=5) if allowed(w)]
    ix = {w: i for i, w in enumerate(W)}
    arcs = []
    for w in W:
        for c in range(6):
            x = w + (c,)
            if x[1:] in ix and allowed(x):
                # 12*T + 5*C + 3*h - 25*L ; the vertex between x[2] and x[3] is the corner or the hook
                arcs.append((ix[w], ix[x[1:]], 3*step_cost(x) + 5*(x[2] != x[3]) + 3*hook(x) - 25))
    d = [0]*len(W)
    for rnd in range(len(W) + 1):
        changed = False
        for u, v, c in arcs:
            if d[u] + c > d[v]: d[v] = d[u] + c; changed = True
        if not changed: break
    ok = all(d[v] >= d[u] + c for u, v, c in arcs)
    print(len(W), 'words of 5 edges,', len(arcs), 'arcs; potential found after', rnd, 'rounds, largest value', max(d), '; claim', 'HOLDS' if ok else 'FAILS')
    assert ok
    # the same quantity on the stored polygons
    n = 0; here = os.path.dirname(os.path.abspath(__file__))
    for line in open(os.path.join(here, 'polygons.txt')):
        name, al, word = line.split(); x = ['ewnsud'.index(c) for c in word]; L = len(x)
        T4 = sum(step_cost([x[(i+j) % L] for j in range(6)]) for i in range(L))
        C = sum(x[i] != x[i-1] for i in range(L)); h = sum(hook([x[(i+j) % L] for j in range(6)]) for i in range(L))
        assert 3*T4 + 5*C + 3*h <= 25*L and 72*int(al) <= 3*T4 + 12*(L-C) + 3*h and 29*int(al) <= 9*L; n += 1
    print(n, 'stored polygons checked')
main()
