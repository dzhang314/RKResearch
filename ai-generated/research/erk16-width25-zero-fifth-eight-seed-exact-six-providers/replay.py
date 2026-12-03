#!/usr/bin/env python3
"""Exact six-provider affine-quotient obstruction for normalized ERK16."""

from itertools import permutations

from flint import fmpq_poly, fq_default_ctx, fq_default_poly_ctx, nmod_poly

P = 103


def main():
    X = fmpq_poly([0, 1])
    wt = X * (1 - X)
    numerator = wt**8
    for _ in range(7):
        numerator = numerator.derivative()
    jac, rem = divmod(numerator, wt)
    assert rem.is_zero() and jac.degree() == 7
    jac /= jac[7]
    assert jac(1 - X) == -jac
    assert all((wt * jac * X**j).integral()(1) == 0 for j in range(7))
    reduced = nmod_poly([
        int(a.numerator) * pow(int(a.denominator), -1, P) % P for a in jac
    ], P)
    assert reduced(0) != 0 and reduced(1) != 0
    assert reduced.gcd(reduced.derivative()).is_one()

    F = fq_default_ctx(P, 4, "w")
    K = fq_default_poly_ctx(F)
    x, zero, one = K.gen(), F(0), F(1)
    J = K([int(a) for a in reduced])
    roots = [a for a, multiplicity in J.roots() if multiplicity == 1]
    assert len(roots) == len(set(roots)) == 7
    assert all(a != zero and a != one for a in roots)

    def integral(f, t=1):
        return K([zero] + [a * F(pow(i + 1, -1, P)) for i, a in enumerate(f)])(t)

    def hull(nodes):
        result = K(1)
        for a in nodes:
            result *= x - a
        return result

    def rank(matrix, cols):
        rows = [list(row) for row in matrix]
        n = 0
        for j in range(cols):
            pivot = next((i for i in range(n, len(rows)) if rows[i][j] != 0), None)
            if pivot is None:
                continue
            rows[n], rows[pivot] = rows[pivot], rows[n]
            c = rows[n][j]
            rows[n] = [a / c for a in rows[n]]
            for i in range(n + 1, len(rows)):
                c = rows[i][j]
                if c != 0:
                    rows[i] = [a - c*b for a, b in zip(rows[i], rows[n])]
            n += 1
        return n

    full = [zero, one] + roots
    weights = {}
    for a in full:
        card = hull(k for k in full if k != a)
        assert card(a) != 0
        weights[a] = integral(card) / card(a)
        assert weights[a] != 0
    Lprime = (x * J).derivative()
    mass_slope = {a: weights[a] * Lprime(1 - a) for a in roots}
    assert all(b != 0 for b in mass_slope.values())

    counts = {}
    def product(a,b):
        return [a[0]*b[0],a[0]*b[1]+a[1]*b[0],a[0]*b[2]+a[2]*b[0],
                a[1]*b[1],a[1]*b[2]+a[2]*b[1],a[2]*b[2]]
    for u in roots:
        for missing in roots:
            cs=[a for a in roots if a != missing]
            r=[a/u for a in cs]
            sig=[mass_slope[u]/mass_slope[a] for a in cs]
            W=x*hull(r)
            IW=integral(W)
            B=[integral(W,a)-s*IW for a,s in zip(r,sig)]
            shared=next((j for j,a in enumerate(r) if a==1),None)
            assert all((b==0)==(j==shared) for j,b in enumerate(B))
            T=[[one,a,IW*a*a] for a in r]
            added=[]
            if shared is not None:
                added=[product(T[shared],[one if i==j else zero for i in range(3)]) for j in range(3)]
            Ps=[None if b==0 else [s*c/b for c in t[:-1]]+[s*t[-1]/b+a*a] for a,s,b,t in zip(r,sig,B,T)]
            rows={}
            for i in range(6):
                f=x*hull(r[j] for j in range(6) if j!=i)
                assert f(r[i]) != 0
                If=integral(f)
                R=[]
                for a,s,b,t in zip(r,sig,B,T):
                    if b==0:
                        R.append(None)
                        continue
                    d=(s*If-integral(f,a))/b
                    R.append([d*t[0],d*t[1],d*t[2]+If*a*a])
                for mask in range(64):
                    if not (mask&(1<<i)):continue
                    js=[j for j in range(6) if mask&(1<<j) and j!=shared]
                    if len(js)<4:continue
                    j,k,*rest=js
                    def quotient(rows):
                        vals=[]
                        for l in rest:
                            aj=(r[k]-r[l])/(r[k]-r[j])
                            ak=(r[l]-r[j])/(r[k]-r[j])
                            vals.append([c-aj*a-ak*b for a,b,c in zip(rows[j],rows[k],rows[l])])
                        return vals
                    pp,rr=quotient(Ps),quotient(R)
                    eq=[]
                    for n in range(len(pp)):
                        for m in range(n+1,len(pp)):
                            eq.append([a-b for a,b in zip(product(pp[n],rr[m]),product(pp[m],rr[n]))])
                    rows[i,mask]=eq
            for order in permutations(range(6)):
                mask=0
                eq=list(added)
                for i in order:
                    mask|=1<<i
                    eq.extend(rows.get((i,mask),()))
                assert rank(eq, 6) == 6
                key = shared is not None
                counts[key] = counts.get(key, 0) + 1
    assert counts == {False: 5040, True: 30240}
    print("35280 six-provider chronologies: quotient tap minors span all six quadratic monomials")
    print("5040 unshared and 30240 shared first-output clocks; all unshared W ports are nonzero")


if __name__ == "__main__":
    main()
