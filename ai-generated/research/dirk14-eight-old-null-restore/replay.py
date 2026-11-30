"""An actual eight-old, two-copy DIRK14 fold with a null first restore."""
import sys
from functools import cache
from itertools import combinations_with_replacement, product
from math import comb, prod
from pathlib import Path
from sympy import CRootOf, Poly, QQ, Rational as Q, cancel, symbols

sys.path.insert(0, str(Path(__file__).resolve().parent.parent /
                       "dirk14-nine-old-latest-clean-restore"))
from core import deriv, feat, model, solved, transpose
from poly import ev, J, hull, mul, quot, read, sub

z0 = symbols("z")
P = 161740*z0*z0-361887*z0+182003
t0, a0 = Q(-1), Q(2)


def H(x):
    return x*(x-2)*(3*x*x-6*x+2)/(6*(71*x-37))


def symbolic():
    x, a = symbols("x a")
    sigma = (x*x*(x-1)**2*(x-a)**2).diff(x)
    p2 = 12*(x-1)*((32*a*a-32*a+7)*x-16*a*a+15*a-3)
    for node, h in zip(map(Q, ("1/4","1/2","3/4","1")),
                       map(Q, ("1/384","-1/48","1/128","-1/84"))):
        assert cancel((sigma-h*p2).subs(x,node)) == 0
    e, out = model([H(t0), z0, H(z0)], t0, a0, Q,
                   lambda v: cancel(v) != 0, lambda _: 0)
    g = z0*(z0-2)*(z0+1)*(2*z0-1)*(4*z0-3)*(4*z0-1)
    F = -(z0-1)*g*g/(750384*(z0-2)*(71*z0-37)**3)
    G = -2*g/(2123*(71*z0-37)**2)
    assert all(cancel(x-y) == 0 for x, y in zip(e, [F*P, Q(0), G*P]))
    assert cancel(out[8]) == 0  # the proposed old ninth feature is singular


@cache
def parts(n, k=1):
    if not n:
        return [()]
    return [(j, *p) for j in range(k, n+1) for p in parts(n-j, j)]


def rank(rows, o):
    E = [list(row) for row in rows]
    r = 0
    for j in range(len(E[0])):
        i = next((i for i in range(r, len(E)) if E[i][j] != o), None)
        if i is None:
            continue
        E[r], E[i] = E[i], E[r]
        for k in range(r+1, len(E)):
            if E[k][j]:
                h = E[k][j]/E[r][j]
                for u in range(j, len(E[0])):
                    E[k][u] -= h*E[r][u]
        r += 1
        if r == len(E):
            break
    return r


def fixture(k, lo, hi):
    pp = Poly(P, z0)
    assert pp.is_irreducible and pp.count_roots(lo, hi) == 1
    assert pp.eval(lo)*pp.eval(hi) < 0 and pp.diff().eval(lo)*pp.diff().eval(hi) > 0
    zz = CRootOf(P, k)
    K = QQ.algebraic_field(zz)
    o, i, z = K.zero, K.one, K.from_sympy(zz)
    q = lambda v: K.from_sympy(Q(v))
    t, a = q(-1), q(2)
    u, b = H(t), H(z)
    e, out = model([u,z,b], t, a, q, bool, lambda _: 0)
    assert e == [o,o,o] and all(out[7]) and not out[8]
    A,c,h,T,R,et,er = out[:7]
    c += [z]
    h += [b]
    Ft = feat(c,h,5,1)
    A += [solved(transpose(Ft),
                 [z**(j+1)/(j+1)+b*ev(T[j],z)+(et*b*b if j==5 else o)
                  for j in range(6)] + [b*ev(E,z) for E in R[:2]],
                 bool, lambda _: 0)]
    D = transpose([solved(Ft,[i if k==j else o for j in range(8)],
                           bool, lambda _: 0)[:6] for k in range(8)])
    cp = lambda j: [v**j if j else i for v in c]
    dec = lambda v: [read(w,v) for w in D]
    copies = (0,5)
    assert [len(w) for w in A] == list(range(1,9))
    assert a not in c and u and b and len(set(c)) == 7
    for row, x, g in zip(A,c,h):
        for j in range(6):
            assert read(row,cp(j)) == x**(j+1)/(j+1)+g*ev(T[j],x)+(et*g*g if j==5 else o)
        for j in range(3):
            assert read(row,[h0*p for h0,p in zip(h,cp(j))]) == g*ev(R[j],x)+(er*g*g if j==2 else o)
    for j in copies:
        at = c[j]
        assert [sum(D[k][l]*at**k for k in range(6)) for l in range(8)] == [
            i if k==j else o for k in range(8)]
        assert [sum(D[k][l]*at**(k+1)/(k+1) for k in range(6)) for l in range(8)] == A[j]+[o]*(7-j)

    B = hull([o,i])
    Phi = hull([o,i,a])
    F = mul(Phi,Phi)
    sig, sig1 = deriv(F), deriv([o]+F)
    assert sig[5] and ev(sig,a) == ev(J(sig),a) == o
    assert dec([g*p for g,p in zip(h,cp(2))]) == [p/852 for p in sig]

    lev=[[]]
    gamma, acts, z7, z8 = [], [], [], []
    old = [[] for _ in range(8)]
    for n in range(1,9):
        lev.append([])
        for ps in parts(n-1):
            chs = [combinations_with_replacement(lev[d],ps.count(d)) for d in sorted(set(ps))]
            for vv in product(*chs):
                ch = [k for rows in vv for k in rows]
                gm = n*prod(gamma[k] for k in ch)
                m = q(Q(n,gm))
                v = [prod((acts[k][l] for k in ch),start=i) for l in range(8)]
                e = sub([o]*(n-1)+[m],dec(v))
                er0 = [p-m*b for p,b in zip(v,cp(n-1))]
                if n <= 5:
                    assert not any(e)
                if n <= 7 or max(ps,default=0) <= 6:
                    assert not any(er0[j] for j in copies)
                if n <= 7:
                    old[n].append(er0)
                if n in (6,7,8) and max(ps,default=0) <= 6:
                    if n == 6:
                        assert e == [b*e[5]/sig[5] for b in sig]
                    assert not any(sub(e,mul(B,quot(e,B))))
                    if n <= 7:
                        z7.append(e+[o]*(7-len(e)))
                    z8.append(e+[o]*(8-len(e)))
                lev[n].append(len(gamma))
                gamma.append(gm)
                acts.append([read(row,v) for row in A])
    assert len(gamma)==200
    assert [rank(sum(old[1:n+1],[]),o) for n in (5,6,7)] == [2,3,5]
    assert rank(z7,o)==4 and rank(z8,o)==6
    anchor = next(p for p in z7 if ev(p,a))
    assert rank(z7+[sig+[o],sig1],o)==4
    Ua = [[r*ev(anchor,a)-s*ev(p,a) for r,s in zip(p,anchor)] for p in z7]
    assert rank(Ua,o)==3 and not any(ev(p,a) for p in Ua)
    w = next(p for p in Ua if ev(J(p),i) or ev(J(p),a))
    return K, zz, w, ev(J(w),i), ev(J(w),a)


INTERVALS = [(Q("0.7633"),Q("0.7635")), (Q("1.4740"),Q("1.4742"))]

if __name__ == "__main__":
    symbolic()
    print("the two physical eighth gates share one exact quadratic; the old-ninth pivot vanishes")
    for k, pair in enumerate(INTERVALS):
        K, zz, w, u, v = fixture(k,*pair)
        print("quadratic embedding", k, ": 72 literal reads, 200 rooted profiles, ranks 2/3/5, Z7=4 and shallow Z8=6")
        print("two derivative modes in the projected Z7, with a live extra unprojected mode at the restore clock")

        assert u == (2-K.from_sympy(zz))/840 and v == 2*u and u
    S = symbols("S")
    J6 = list(map(Q, ("4/429", "-24/143", "150/143", "-40/13", "60/13", "-24/7", "1")))
    assert all(sum(a/(i+j+3) for i,a in enumerate(J6)) == 0 for j in range(6))
    I = [sum(J6[j]*comb(j,k) for j in range(k,7))*(-1)**k/(k+1) for k in range(7)]
    p = sum(v*(2-2**(j+1))*S**j for j,v in enumerate(I))
    expect = -2*S*(3*S-1)*(3003*S**4-3432*S**3+1331*S**2-198*S+9)/1001
    assert cancel(p-expect) == 0 and p.subs(S,Q(1,3)) == 0
    assert sum(v*Q(1,3)**j for j,v in enumerate(I)) == Q(17,729729)
    assert p.diff(S).subs(S,Q(1,3)) != 0
    print("rational old scale 1/3: live projected Jacobi orientation and nonzero primitive foot")
