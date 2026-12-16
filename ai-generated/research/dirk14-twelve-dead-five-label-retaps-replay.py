"""Pinned DIRK14 five-shared mask: exact split checks for §§15.2,15.4."""
from itertools import permutations
from math import prod

p = 1237
nodes = [184, 435, 507, 731, 803, 1054]
D = [1, -27, 225, -825, 1485, -1287, 429]
L = [-1, 56, -756, 4200, -11550, 16632, -12012, 3432]

def hull(xs):
    f = [1]
    for x in xs:
        f = [(-x*(f[i] if i < len(f) else 0)+(f[i-1] if i else 0)) % p
             for i in range(len(f)+1)]
    return f

def at(f, x):
    s = 0
    for a in reversed(f):
        s = (s*x+a) % p
    return s

def J(f):
    return [0]+[x*pow(i+1, -1, p) % p for i, x in enumerate(f)]

def det(M):
    M = [[x % p for x in r] for r in M]
    d = 1
    for j in range(len(M)):
        i = next((i for i in range(j, len(M)) if M[i][j]), None)
        if i is None:
            return 0
        if i != j:
            M[i], M[j], d = M[j], M[i], -d
        v = M[j][j]
        d = d*v % p
        for i in range(j+1, len(M)):
            q = M[i][j]*pow(v, -1, p) % p
            for k in range(j, len(M)):
                M[i][k] = (M[i][k]-q*M[j][k]) % p
    return d

assert len(set(nodes) | {0, 1}) == 8
assert [429*x % p for x in hull(nodes)] == [x % p for x in D]
retap, retap_cleared, num_s, dets, num_t, normalized = [], [], [], [], [], []
for a, b in permutations(nodes, 2):
    # Forward retap; a,b are ordered original-clock values.
    proper = [x for x in nodes if x not in (a, b)]
    F = J(hull([0]+proper))
    Ha, Hb = hull([0]+proper+[b]), hull([0]+proper+[a])
    da, db = at(Ha, a), at(Hb, b)
    assert da and db
    k, l = at(F, a)*pow(da, -1, p), at(F, b)*pow(db, -1, p)
    JT = J([f-k*g-l*h for f, g, h in zip(F, Ha, Hb)])
    K = (at(L, a)*at(JT, b)-at(L, b)*at(JT, a)) % p
    assert K
    retap.append(K)
    retap_cleared.append(K*da*db % p)

    # Reflected shear; here a,b play h,r in the paper.
    shared = [1]+proper
    live = [0, b]+shared
    Hxi = {x: hull([t for t in live if t != x]) for x in live}
    U = {x: at(J(f), b) for x, f in Hxi.items()}
    dr = at(Hxi[b], b)
    assert dr
    R = U[b]
    M = det([[1, x, U[x], x*U[x], x*x*U[x]] for x in shared])
    T = [(R*R+U[q]*(dr*(b-q)*pow(2, -1, p)-R)) % p for q in shared]
    assert R and M and all(T)
    num_s.append(R)
    dets.append(M)
    num_t.extend(T)
    normalized.append(R*R*pow(dr, -6, p)*M*prod(T) % p)

data = [prod(v) % p for v in (retap, retap_cleared, num_s, dets, num_t, normalized)]
assert [len(v) for v in (retap, retap_cleared, num_s, dets, num_t, normalized)] == [30, 30, 30, 30, 150, 30]
assert data == [40, 329, 545, 509, 517, 592]
print("pinned forward/late-shear split products", data)
