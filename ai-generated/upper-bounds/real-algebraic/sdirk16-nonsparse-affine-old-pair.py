#!/usr/bin/env python3
"""One-mask exclusion and generic clock finiteness for b=2a-1."""
from functools import lru_cache
from math import comb
from pathlib import Path
from runpy import run_path

assert __debug__
base = Path(__file__).resolve().parent
p = run_path(str(base / "sdirk16-nonsparse-complementary-old-pair.py"))
Ball, K0, one, zero, M, hull, mul, add, scale, peval, RT, xp, mu, sep, margin, cover, project, quotient_at_one = (
    p[k] for k in ("Ball", "K", "one", "zero", "M", "hull", "mul", "add", "scale",
                   "peval", "RT", "xp", "mu", "sep", "margin", "cover",
                   "project", "quotient_at_one")
)
R0, R1, R2, moments, det = (
    p["prior"][k] for k in ("R0", "R1", "R2", "moments", "det")
)
Rcoeff = (R0, R1, R2)

def old_data(a):
    D = sep(a**3 - 7*a*a + 10*a - 2)
    K = add(K0, scale(hull([one, a]), -(3*a-5)/D))
    s = sep(peval(K, a))
    h = 2*K[2]/3-1
    C = add([1+K[1]+h], scale(xp(one), h/(2*s)), [zero, 2*K[2]/3])
    return K, C

def mask_cut(a, T, index):
    old = [one, a, 2*a-1]
    K, C = old_data(a)
    for x in old:
        sep(peval(K, x)); sep(peval(C, x))
    w, tau = project(hull(old), T)
    sites = old + [w, T, tau]
    for i, x in enumerate(sites):
        for y in sites[:i]:
            sep(x-y)
    Dw = sep(M(hull(old + [T, tau])))
    Dc = sep(M(hull([x for j, x in enumerate(old) if j != index] + [T, tau, w])))
    return Dw * peval(mu(K), w) + Dc * peval(K, old[index]) * sep(peval(C, w))

# Polynomials in T are the entries of the small Sylvester matrix.
def sylvester(P, Q):
    n, m = len(P)-1, len(Q)-1
    return [[[zero]]*j + A[::-1] + [[zero]]*(k-1-j)
            for A, k in ((P, m), (Q, n)) for j in range(k)]

def polynomial_det(A):
    n = len(A)
    @lru_cache(None)
    def d(mask):
        if not mask:
            return [one]
        row = n-mask.bit_count()
        terms = []
        for i, u in enumerate(A[row]):
            if (mask >> i) & 1:
                if len(u) == 1 and u[0].lo == u[0].hi == 0:
                    continue
                sign = (-1)**((mask & ((1 << i)-1)).bit_count())
                terms.append(scale(mul(u, d(mask ^ (1 << i))), sign))
        return add(*terms) if terms else [zero]
    return d((1 << n)-1)

def quotient(P, Q):
    rem = P[:]
    ans = [zero]*(len(P)-len(Q)+1)
    leading = sep(Q[-1])
    for j in range(len(ans)-1, -1, -1):
        v = rem[j+len(Q)-1]/leading
        ans[j] = v
        for k, q in enumerate(Q):
            rem[j+k] -= v*q
    assert all(r.contains0() for r in rem)
    return ans

def verify_mask():
    side = []
    tt = cover([peval(P, one) for P in Rcoeff], 120)
    assert len(tt) == 2
    for T in tt:
        uu = cover(quotient_at_one(RT(T)), 120)
        assert len(uu) == 3
        for u in uu:
            side.extend((mask_cut((u+1)/2, T, 1), mask_cut(u, T, 2)))
    assert len(side) == 12 and min(map(margin, side)) > Ball.unit//4096

    # P_T(h) and (P_T(2h)-P_T(h))/h, with P_T(h)=R_T(1+h).
    shifted = [[sum(comb(j, i)*R[j] for j in range(i, 5))
                for i in range(5)] for R in Rcoeff]
    Pco = [list(u) for u in zip(*shifted)]
    Qco = [scale(Pco[i], 2**i-1) for i in range(1, 5)]
    proj = quotient(polynomial_det(sylvester(Pco, Qco)), Pco[4])
    assert len(proj) == 13
    major, drop = cover(proj, 110), cover(Pco[4], 110)
    assert len(major) == 4 and len(drop) == 2
    centers, discarded = [], [0, 0]
    for tlist, degree in ((major, 4), (drop, 3)):
        for T in tlist:
            P = [peval(F, T) for F in Pco[:degree+1]]
            Q = [u*(2**i-1) for i, u in enumerate(P) if i]
            hh = cover(P, 110)
            assert len(hh) == degree
            for h in hh:
                if not peval(Q, h).contains0():
                    discarded[4-degree] += 1
                    continue
                assert degree == 4
                sep(h)
                centers.append(mask_cut(h+1, T, 0))
    assert discarded == [12, 6]
    assert len(centers) == 4 and min(map(margin, centers)) > Ball.unit//2
    print("Affine old pair, exactly one mask: 12 side + 4 central cuts; 6 leading-drop root boxes rejected.")

# Outside polynomial coefficients are in X; inside coefficients in w.
def xmul(P, Q):
    out = [[zero] for _ in range(len(P)+len(Q)-1)]
    for i, u in enumerate(P):
        for j, v in enumerate(Q):
            out[i+j] = add(out[i+j], mul(u, v))
    return out

def xm(P, j=0):
    return add(*(scale(v, moments[i+j]) for i, v in enumerate(P)))

def delta(P, j):
    return add(*(scale(v, moments[i+j+1]/(i+1)-moments[i+j]) for i,v in enumerate(P)))

def remainder(P, monic_tail):
    P = P[:]
    for k in range(len(P)-1, 2, -1):
        v = P[k]
        for i, h in enumerate(monic_tail):
            P[k-3+i] -= v*h
    return (P+[zero]*3)[:3]

def verify_generic_norms():
    # a=0, b=-1: K=-3X²+9X/2-1, C=1-X/2, gamma=1/2.
    # The three exact cubic rows are listed up to a nonzero scalar.
    old, gamma = [one, zero, -one], one/2
    K, C = old_data(zero)
    cubics = [[56, -46, -15, 5], [12, -66, -5, 5], [-96, -238, 5, 15]]
    Q = [[v] for v in hull(old)]
    Qw = xmul(Q, [[zero,-one],[one]])
    E0, E1 = (delta(Qw, j) for j in (0, 1))
    vertical = E0[0]*E1[1] - E0[1]*E1[0]
    assert margin(vertical) > Ball.unit//2
    T = [scale(E1,-1),E0]
    m = xmul(Qw,T)
    B,U = xm(m),xm(m,1)
    tail = xmul(T,[scale(U,-1),B])
    Dw = xm(xmul(Q,tail))
    E00,E01,E11 = mul(E0,E0),mul(E0,E1),mul(E1,E1)
    rr,col = [],[zero]
    for i,x in enumerate(old):
        Qi = hull([v for j,v in enumerate(old) if i != j])
        Ni = xm(xmul([[q] for q in Qi],tail))
        g = sep(peval(K,x))
        Ri = add(scale(E00,peval(R0,x)),scale(E01,peval(R1,x)),scale(E11,peval(R2,x)))
        rr.append(scale(Ri,one/g))
        kd = [K[1]+K[2]*x,K[2]]
        br = add(scale(mul(Dw,add(mul(C,kd),scale(Qi,-gamma))),one/g),mul(C,Ni))
        col = add(col,scale(mul(Ri,br),one/sep(peval(Qi,x))))
    out = []
    for z,Ri,H in zip(old,rr,cubics):
        Cz = peval(C,z)
        G = add(scale(mul(Dw,Ri),gamma),mul([1+(z-2)*Cz,-Cz],col))
        h = [Ball.fromval(t)/H[-1] for t in H[:-1]]
        cols = [remainder([zero]*i+G,h) for i in range(3)]
        out.append(det(list(zip(*cols))))
    assert len(out) == 3 and min(map(margin,out)) > (1<<35)*Ball.unit
    print("Affine old pair, generic: 3 nonzero clock-cubic norms and separated vertical determinant.")

if __name__ == "__main__":
    verify_mask()
    verify_generic_norms()
