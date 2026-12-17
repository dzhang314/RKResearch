#!/usr/bin/env python3
"""Seedless forward row 8, conditioned on the reverse degree-75 Xi base."""
from hashlib import sha256
from math import comb, prod
from pathlib import Path
import sys
import warnings

import sympy as S

SUPPLIER_SHA = "85cdf916e0d130e1350ba80f910f553c10897539e80997f29acae269d04f45cd"
assert len(sys.argv) == 2
supplier = Path(sys.argv[1])
source = supplier.read_bytes()
assert sha256(source).hexdigest() == SUPPLIER_SHA
G = {"__name__": "_xi_seedless_row8_supplier", "__file__": str(supplier)}
exec(compile(source, str(supplier), "exec"), G)
p = 1013

# Proper (4,6) contact: normalized p_1=1, m_4=-4/35. These are
# the scalar bank moments, not auxiliary tableau variables.
a, t = S.symbols("a t")
pc = [S.Integer(1), -3*(t+1)/(2*a), (t+1)*(t+2)/(2*a**2),
      -(t+1)*(t+2)*(t+3)/(24*a**3)]
u = pc[1]
rho = S.cancel(pc[2]/u**2)
M = dict(enumerate(map(S.factor, [
    -S.Rational(2,315)*(3*rho-1)*(9*rho-4)*u**2,
    -(9*rho-4)*u/105, -S.Rational(4,35), 6/(7*u),
    -12/(7*rho*u**2), 18/(rho*(9*rho-1)*u**3)
]), 2))
def momden(n):
    return prod(n+j for j in range(1, 8))
for n in (0, 1):
    M[n] = S.together(sum(
        M[k]*S.Rational(momden(k), momden(n))
        * prod(S.Rational(n-j, k-j) for j in range(2,8) if j != k)
        for k in range(2, 8)
    ))

clear = 1400*a**3*(t+1)*(t+2)*(t+3)
U = S.cancel(clear*sum(pc[i]*(M[i+1]-a*M[i]) for i in range(4)))
V = S.cancel(clear*sum(pc[i]*M[i+1]/(i+2) for i in range(4)))
assert (S.degree(U,t), S.degree(V,t)) == (7, 6)
rho_a = S.Poly(S.resultant(U, V, t), a).primitive()[1]
assert rho_a.degree() == 42 and min(j for (j,), _ in rho_a.terms()) == 19
rho_a = S.Poly(rho_a.as_expr()/a**19, a)
assert rho_a.degree() == 23 and rho_a.nth(0)
coeff = [int(rho_a.nth(i)) % p for i in range(24)]
assert coeff[0] and coeff[-1]

# Q = a^3 [U (J p)/X - V (X-a) p/X]. The extra a^3 clears
# the actual contact-profile denominators, not numerical clock cases.
qsym = [S.cancel(a**4*V*pc[0])] + [
    S.cancel(a**3*(U*pc[i-1]/(i+1)-V*(pc[i-1]-a*(pc[i] if i<4 else 0))))
    for i in range(1,5)
]
assert [S.degree(c,t) for c in qsym] == list(range(6,11))
assert S.Poly(qsym[-1],t).LC() == -S.Rational(1,24)
for c in qsym[2:]:
    assert c.subs(t,-1) == 0 or S.cancel(c.subs(t,-1)) == 0
for c in qsym[3:]:
    assert c.subs(t,-2) == 0 or S.cancel(c.subs(t,-2)) == 0
qmaps = [S.Poly(q,t,a).terms() for q in qsym]

nn, ss = G["data"](p)
n = nn[2]
assert len(n) == 76 and n[-1] == 996 and ss[2][0] == 0
assert G["gcd"](n, [j*c % p for j,c in enumerate(n) if j], p) == [1]
with warnings.catch_warnings():
    warnings.simplefilter("ignore", G["SymPyDeprecationWarning"])
    fac = [([int(c)%p for c in f.all_coeffs()[::-1]], e)
           for f,e in S.factor_list(S.Poly.from_list(n[::-1],S.Symbol("z"),modulus=p))[1]]

prod_base = [1]
duties = []
for f, exponent in fac:
    assert exponent == 1 and f[-1] == 1
    prod_base = [int(c) for c in G["iprod"](prod_base,f,p)]
    K, cf, _ = G["xi_residue_data"](f,p,True)

    # The actual proper forward clock is a=1-Y on the reflected clock fibre.
    # Check that the homogeneous zero-denominator branch is a unit here.
    rho_ref = [K.lift(sum((-1)**j*comb(i,j)*coeff[i] for i in range(j,24)))
               for j in range(24)]
    G["pinv"](rho_ref,cf,K)

    # Over each residue field the elected Xi triple already accounts for
    # degree 3 by linear/quadratic factors. After extracting ALL factors
    # of degree 1 or 2, a nonconstant remainder of degree 3 or 4 is
    # irreducible; check the full moving polynomial product.
    A1,A2 = G["low_degree_factors"](cf,p**K.d,K)
    factors = A1+A2
    rest = cf
    for factor in factors:
        rest, rem = G["pd"](rest,factor,K)
        assert not rem
    if len(rest)>1:
        assert len(rest) in (4,5)
        factors = factors+[rest]
    else:
        assert len(rest)==1 and not K.nz(K.minus(rest[0],K.one))
    prod_clock = [K.one]
    for factor in factors:
        assert not K.nz(K.minus(factor[-1],K.one))
        prod_clock = G["pm"](prod_clock,factor,K)
    assert len(prod_clock)==8 and all(not K.nz(K.minus(x,y)) for x,y in zip(prod_clock,cf))

    # Forward monic moving P_sigma(X) is -cf(1-X).
    cf0 = [G["sumK"]([K.scl(cf[i],(-1)**(j+1)*comb(i,j)) for i in range(j,8)],K)
           for j in range(8)]
    for factor in factors:
        E = G["Efield"](K,factor)
        Y = G["prem"]([K.zero,K.one],factor,K)
        a0 = E.minus(E.one,Y)
        E.inv(a0)
        C, rem = G["pd"]([E.lift(c) for c in cf0],[E.minus(E.zero,a0),E.one],E)
        assert not rem and len(C)==7
        E.inv(C[0])
        assert not E.nz(E.minus(C[-1],E.one))
        ap = [E.one]
        for _ in range(max(i for q in qmaps for (_,i),_ in q)):
            ap.append(E.times(ap[-1],a0))

        Q = []
        for terms in qmaps:
            q = [E.zero]*(max(j for (j,_),_ in terms)+1)
            for (j,i),c in terms:
                val = int(S.numer(c))*pow(int(S.denom(c)),-1,p)%p
                q[j]=E.plus(q[j],E.times(E.lift(K.lift(val)),ap[i]))
            Q.append(G["ptr"](q,E))
        assert [len(z)-1 for z in Q]==list(range(6,11))
        assert not E.nz(E.minus(Q[-1][-1],E.lift(K.lift(-pow(24,-1,p)))))

        # Multiply by the quartic leader once per X-leading cancellation.
        R = [[c] if E.nz(c) else [] for c in C]
        for i in range(6,3,-1):
            for j in range(i):
                val=G["pm"](Q[-1],R[j],E)
                if j>=i-4:
                    val=G["ps"](val,G["pm"](R[i],Q[j-i+4],E),E)
                R[j]=val
            R.pop()
        assert len(R[0])==31
        paid = [E.lift(K.lift(j)) for j in (2,5,4,1)] # (t+1)^2(t+2)
        reduced=[]
        for v in R:
            q, rem = G["pd"](v,paid,E)
            assert not rem
            reduced.append(q)
        assert len(reduced[0])==28
        E.inv(reduced[0][-1])
        gg=reduced[0]
        for v in reduced[1:]:
            if v:
                gg=G["pg"](gg,v,E)
        assert len(gg)==1
        duties.append((K.d,len(factor)-1))
assert prod_base==[v*pow(n[-1],-1,p)%p for v in n]
assert len(duties)==24 and sum(d*k for d,k in duties)==525
print("Reverse Xi-/seedless forward row8:",p,"base/fibres",duties)
print("Paid exact factor (t+1)^2(t+2); monic degree 27; residual gcd 1 throughout; rank",525*27)
