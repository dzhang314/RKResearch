#!/usr/bin/env python3
"""Exact shared four-dirty-head cuts for ordinary strict SDIRK10 at width 15."""
from itertools import combinations, permutations, product
from sympy import Poly, QQ, Rational, Symbol, expand, gcd

u, v = Symbol("u"), Symbol("v")
p = lambda f: Poly(f, u, domain=QQ)
def head(kind, d):
    k = 1 + 2*d - d*d
    h = -2 + d + 4*d*d - d**3 if kind == "A" else 1
    t = 3*d - 2 if kind == "A" else 0
    D3 = 4*d**3 - 12*d*d + 3*d + 2
    g = (h, k*h, -k*D3 if kind == "A" else k)  # common denominator 2*h
    Q = (-2*h + 2*t*(1+d), 4*h - 2*t*(2+d), -h + 2*t)
    guards = (k,h) + ((t,D3,d-1,d-2) if kind == "A" else ())
    def fourth(x):
        q0,q1,q2 = Q
        b = 6*h*(x-1) - 3*k*q1 - 2*q2*(k*(x+1)+x-1)
        m = 3*k*(q0*(x-1) + q1*(Rational(1,2)*x*x-x) + q2*(Rational(1,3)*x**3-x*x))
        return b,m  # common multiplier 6*h*k of B, mu(U)
    return h,g,guards,fourth

def unit_after_guards(polys, guards):
    r = p(0)
    for f in polys:
        r = gcd(r,p(f))
    assert not r.is_zero
    s = p(1)
    for f in guards:
        s *= p(f)
    assert not s.is_zero
    d0 = r.degree()
    while r.degree():
        t = gcd(r,s)
        if not t.degree():
            break
        r = r.exquo(t)
    assert r.degree() == 0
    return d0

counts = [0,0,0]
maxg = [0,0]
for a,b in product("AS",repeat=2):
    for pi in permutations(range(4),3):
        x = [1,1+u,1+2*u if a=="A" else 3-u,v]
        i0,i1,i2 = pi
        r = expand(x[i2]-2*x[i1]+x[i0] if b=="A" else x[i1]+x[i2]-2*x[i0]+2)
        different = 3 in pi
        if different:
            assert r.coeff(v)
            x[3] = -r.subs(v,0)/r.coeff(v)
        scale = 1+x[i0]
        d = x[i0]-x[i1]
        hf,gf,df,fwd = head(a,u)
        hr,g0,dr,rev = head(b,d)
        gr = dict(zip(pi,g0))
        known = [i for i in pi if i!=3]
        guards = (scale,*df,*dr,*(x[i]-x[j] for i,j in combinations(range(4 if different else 3),2)))
        if any(not p(f) for f in guards):
            assert different
            counts[0] += 1
            continue
        rows = [gf[i]*gr[j] - gf[j]*gr[i] for i,j in combinations(known,2)]
        if different:
            i = known[0]
            j, = set(range(3)).difference(pi)
            BF,MF = fwd(x[3])
            BR,MR = rev(scale-x[j])
            rows += [BF*gr[3]*gf[i] - 2*hf*MF*gr[i],
                     BR*gr[i]*gf[j] - 2*hr*MR*gf[i]]
            maxg[0] = max(maxg[0],unit_after_guards(rows,guards))
            counts[1] += 1
        else:
            rows += [r]
            if (a,b,pi) == ("A","A",(2,1,0)):
                rows += [fwd(1+u)[0]]
            maxg[1] = max(maxg[1],unit_after_guards(rows,guards))
            counts[2] += 1
assert counts == [6,66,24] and maxg == [5,1]
print("Exact four-label two-head guards: 6 inadmissible, 66 different, 24 same")
print("Largest raw gcd degrees before paid deflation:",maxg)
