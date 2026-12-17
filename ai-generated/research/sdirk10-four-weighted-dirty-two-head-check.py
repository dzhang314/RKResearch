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


def lost_forward_ap():
    """Paid singular and repeated configurations in the four-dirty dead head."""
    v = Symbol("v")
    receipts = []
    for u0 in (1,2):
        old = [1,1+u0,1+2*u0]
        e = 1 if u0 == 1 else 0
        a0 = old[e]
        c0 = Rational(1,2) if u0 == 1 else 1
        U0 = lambda x: Rational(1,2)*(x if u0 == 1 else 1)
        theta = lambda x: c0*(x-a0)**2-2*c0*(x-a0)-1
        T = Poly((v-old[0])*(v-old[1])*(v-old[2]),v,domain=QQ)
        C = Poly(v**3,v,domain=QQ).rem(T)
        E = Poly(v**3-v**4/4+C.nth(0)*(v-1)+C.nth(1)*(v**2/2-v)
                 +C.nth(2)*(v**3/3-v**2),v,domain=QQ)
        assert gcd(E,Poly(U0(v)*theta(v),v,domain=QQ)).degree()==0
        for unknown in ((e,),(3,),(e,3)):
            linked = len(unknown)==2
            counts = [0,0,0,0]
            cuts = []
            for pi in permutations(range(4),3):
                for kind in "AS":
                    x = old+[v]
                    a,b,c = (x[i] for i in pi)
                    line = Poly(c-2*b+a if kind=="A" else b+c-2*a+2,v,domain=QQ)
                    if line.nth(1):
                        x[3] = -line.nth(0)/line.nth(1)
                    elif line.nth(0):
                        counts[0] += 1
                        continue
                    a,b,c = (x[i] for i in pi)
                    h,g,guards,fourth = head(kind,a-b)
                    r = dict(zip(pi,g))
                    f = {i:U0(x[i]) for i in range(4) if i not in unknown}
                    P = -theta(x[3])
                    guards = (a+1,*guards,*f.values(),
                              *(x[i]-x[j] for i,j in combinations(range(4),2)))
                    if any(z==0 for z in guards) or (linked and P==0):
                        counts[1] += 1
                        continue
                    known = [i for i in pi if i in f]
                    i = known[0]
                    crosses = [f[i]*r[j]-f[j]*r[i] for j in known[1:]]
                    if linked and e in r and 3 in r:
                        crosses += [r[3]-P*r[e]]
                    assert all(not expand(z).has(v) for z in crosses)
                    if any(crosses):
                        counts[2] += 1
                        continue
                    j, = set(range(4)).difference(pi)
                    B,M = fourth(a+1-x[j])
                    if j in f:
                        q = B*r[i]*f[j]-2*h*M*f[i]
                    else:
                        assert linked
                        q = B*P*r[e]-2*h*M if j==3 else B*r[3]-2*h*P*M
                    assert q!=0 and not expand(q).has(v)
                    cuts.append(q)
                    counts[3] += 1
            receipts.append((tuple(counts),tuple(cuts)))
    assert receipts == [
        ((10,21,15,2),(80,80)), ((10,20,18,0),()), ((10,20,18,0),()),
        ((10,20,14,4),(896,-2208,896,-2208)), ((10,20,16,2),(-24,-24)),
        ((10,20,18,0),()),
    ]
    print("Four weighted dirty labels, early-dead lost AP u=1 or 2:",receipts)

if __import__("sys").argv[1:] == ["--lost-forward-ap"]:
    lost_forward_ap()


def repeated_forward_fourth():
    """Regular weighted-dirty chart: a literal repeat involving the sole dead."""
    v = Symbol("v")
    def retain(F,guards):
        for z in guards:
            q = p(z)
            if q.is_zero:
                return p(1)
            while F.degree()>0:
                D = gcd(F,q)
                if D.degree()==0:
                    break
                F = F.exquo(D)
        return F.monic()
    counts = [[0]*5 for _ in range(2)]
    degrees = []
    for af in "AS":
        old = [1,1+u,1+2*u if af=="A" else 3-u]
        hf,f,df,F4 = head(af,u)
        for e,a0 in enumerate(old):
            F,_ = F4(a0)
            F = retain(p(F),(*df,*f,*(x-y for x,y in combinations(old,2))))
            if F.degree()==0:
                continue
            degrees.append(F.degree())
            for dead_old in (False,True):
                cnt = counts[dead_old]
                know = [i for i in range(3) if not dead_old or i!=e]
                for pi in permutations(range(4),3):
                    for ar in "AS":
                        x = old+[v]
                        a,b,c = (x[i] for i in pi)
                        rel = Poly(c-2*b+a if ar=="A" else b+c-2*a+2,v)
                        A = F
                        if rel.nth(1):
                            x[3] = -rel.nth(0)/rel.nth(1)
                        else:
                            A = gcd(A,p(rel.nth(0)))
                        if A.degree()==0:
                            cnt[0] += 1
                            continue
                        a,b,c = (x[i] for i in pi)
                        hr,g,dr,R4 = head(ar,a-b)
                        r = dict(zip(pi,g))
                        A = retain(A,(a+1,*dr,
                                      *(x[i]-x[j] for i,j in combinations(range(4),2)
                                        if not expand(x[i]-x[j]).has(v))))
                        if A.degree()==0:
                            cnt[1] += 1
                            continue
                        shared = [i for i in pi if i in know]
                        i = shared[0]
                        for k in shared[1:]:
                            A = gcd(A,p(f[i]*r[k]-f[k]*r[i]))
                        if A.degree()==0:
                            cnt[2] += 1
                            continue
                        j, = set(range(4)).difference(pi)
                        assert x[3]!=v and j in know
                        B,M = R4(a+1-x[j])
                        A = retain(A,(B,M))
                        if A.degree()==0:
                            cnt[3] += 1
                            continue
                        assert gcd(A,p(B*r[i]*f[j]-2*hr*M*f[i])).degree()==0
                        cnt[4] += 1
    assert degrees==[2,5,3,3,3]
    assert counts==[[54,20,162,0,4],[54,20,60,4,102]]
    print("Regular forward fourth repeats excluded, retained head degrees:",degrees)
    print("Dead fourth / dead old: geometry, guards, common cross, reverse guard/cross:",counts)

if __import__("sys").argv[1:] == ["--regular-forward-repeat"]:
    repeated_forward_fourth()
