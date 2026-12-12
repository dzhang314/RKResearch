#!/usr/bin/env python3
"""Bounded p251 Gram and marked-Hermite screen for the late-ghost subcase."""
from hashlib import sha256
from itertools import combinations, permutations
from json import dumps
from os import environ, pathsep
from pathlib import Path
from sys import argv

from flint import fq_default_ctx, fq_default_poly_ctx, fmpz_mod_poly_ctx, nmod_poly


P, CAP, DEN = 251, 240, 420
BASE = "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-"
PREFLIGHT = BASE + "one-exterior-all-live-late-ghost-gram-p251-preflight"
PREFLIGHT_SEAL = "6560a01fa580bf845348a9c51746e7898660dbbb7a1c4eabfe098955eac66425"
NORM = "b89d486ba3296e18555271a688555b48787f8f979def0e48b2740835bdc3621b"
FACTOR_DIGESTS = {
    1: "496b4b3dda47e0ca18ce77873bb45ec72a6abf9757225904ac56b018fb69e41a",
    24: "56d932792351303b5dcd0cb246317f804c590cb018640e01cfd1a5c1ab58e030",
    215: "4f45690ddddd41fc510be91becd2cba6388725a7b9722cef667c9c0c18133fa2",
}


def checked_preflight():
    home = Path(__file__).resolve().parent
    roots = (Path(p).resolve() for p in
             environ.get("RK_M5_INPUT_ROOTS", str(home.parent)).split(pathsep))
    def manifest(p):
        f = p / PREFLIGHT / "SHA256SUMS"
        return f.is_file() and sha256(f.read_bytes()).hexdigest() == PREFLIGHT_SEAL
    folder = next(p / PREFLIGHT for p in roots if manifest(p))
    entries = {n:h for h,n in (s.split(maxsplit=1) for s in
                                (folder/"SHA256SUMS").read_text().splitlines())}
    source = folder/"preflight.py"
    data = source.read_bytes()
    assert sha256(data).hexdigest() == entries["preflight.py"]
    ns = {"__name__": "checked_preflight", "__file__": str(source)}
    exec(compile(data, str(source), "exec"), ns)
    assert (ns["P"], ns["CAP"], ns["DEN"]) == (P, CAP, DEN)
    return ns, ns["load_checked_comparison"]()


def parameter_factors(pre, cmp, direct):
    ys, repeat, zero, ds = pre["samples"](cmp, direct)
    assert (len(ys), repeat, zero, ds) == (P, [230], [37], [2,3,4,5,6,7,10,12])
    cmp["DEGREE"] = CAP
    N = cmp["interpolate"](ys, P, direct)
    assert N.degree() == CAP and N[CAP] == 119
    assert all(N(t) == y for t,y in enumerate(ys)) and pre["digest"](N) == NORM
    assert N.gcd(N.derivative()).degree() == 0
    lc, factors = N.factor()
    factors = sorted(factors, key=lambda fe: fe[0].degree())
    assert lc == 119 and [(f.degree(),e) for f,e in factors] == [(1,1),(24,1),(215,1)]
    K = fmpz_mod_poly_ctx(P)
    rebuilt = nmod_poly([int(lc)], P)
    for f,e in factors:
        assert pre["digest"](f) == FACTOR_DIGESTS[f.degree()]
        assert K(list(map(int,f.coeffs()))).is_irreducible()
        rebuilt *= f**e
    assert rebuilt == N
    print(f"p251 degree {CAP}, lc 119; square-free factors 1,24,215; norm sha256={NORM}")
    return K, [f for f,_ in factors]


def gram(tau, r, direct):
    if direct:
        powers = (1,r,r*r,r**3)
        z = [sum((DEN//(j+i+2))*tau[i]*powers[i] for i in range(4))
             for j in range(3)]
    else:
        e1,e2,e3 = -tau[2],tau[1],-tau[0]
        z = [(DEN//(j+5))*r**3 - (DEN//(j+4))*e1*r**2
             + (DEN//(j+3))*e2*r - (DEN//(j+2))*e3 for j in range(3)]
    return z[0]*z[2]-z[1]**2


def marked(R, tau, r, direct):
    x = R.gen()
    v = -x*(x-r)
    if direct:
        # Differentiate det(M_D + t M_v) at t=0 by its six permutations;
        # compute D by derivatives in the cubic algebra, not the expanded row.
        D = ((3*x-2*r)*tau.derivative()-v*tau.derivative().derivative()) % tau
        def columns(g):
            return tuple((g*x**i) % tau for i in range(3))
        mat, bor = columns(D), columns(v)
        ans = 0
        for p in permutations(range(3)):
            sign = (-1)**sum(p[i]>p[j] for i,j in combinations(range(3),2))
            for i,j,k in ((0,1,2),(1,2,0),(2,0,1)):
                ans += sign*bor[p[i]][i]*mat[p[j]][j]*mat[p[k]][k]
        return ans
    e1,e2,e3 = -tau[2],tau[1],-tau[0]
    D = R([15*e3-2*r*e2,6*r*e1-12*e2,7*e1-12*r])
    def tr(g):
        g %= tau
        return 3*g[0]+e1*g[1]+(e1*e1-2*e2)*g[2]
    D2 = D*D % tau
    tr1 = tr(D)
    tr2 = (tr1*tr1-tr(D2))*pow(2,-1,P)
    return tr(v*(D2-D*tr1+R([tr2])))


def coordinates(elements):
    return [list(map(int,a.to_list())) for a in elements]


def digest(values):
    return sha256(dumps(coordinates(values), separators=(",",":")).encode()).hexdigest()


def screen(K, factors, cmp, direct):
    survivors = []
    for f in factors:
        d = f.degree()
        F = fq_default_ctx(modulus=K(list(map(int,f.coeffs()))),
                           var="z", fq_type="FQ_NMOD")
        R = fq_default_poly_ctx(F)
        theta = F.gen()
        W = R([a+theta*b for a,b in zip(cmp["J7"],cmp["J6"]+[0])])
        assert W.degree() == 7 and W[0] != 0 and W.gcd(W.derivative()).degree() == 0, d
        lead, factors_W = W.factor()
        pool = []
        product = R([lead])
        for g,e in factors_W:
            assert e == 1 and 1 <= g.degree() <= 7 and g[g.degree()] == 1 and g.is_irreducible()
            product *= g
            pool.append(g)
        assert product == W
        degrees = sorted(g.degree() for g in pool)
        assert sum(degrees) == 7
        roles = []
        qualified = 0
        for k,g in enumerate(pool):
            if g.degree() != 1:
                continue
            r = -g[0]
            assert r != 0 and W(r) == 0
            rest = pool[:k]+pool[k+1:]
            for n in range(1,min(3,len(rest))+1):
                for gs in combinations(rest,n):
                    if sum(h.degree() for h in gs) != 3:
                        continue
                    tau = R([1])
                    for h in gs:
                        tau *= h
                    assert tau.degree() == 3 and tau[3] == 1
                    assert tau[0] != 0 and tau(r) != 0 and (W % tau).is_zero()
                    qualified += 1
                    if gram(tau,r,direct) == 0:
                        roles.append((r,tau))
        assert 0 < qualified <= 140, (d,degrees,qualified)
        assert len(roles) == 1, (d,degrees,qualified,len(roles))
        r,tau = roles[0]
        T = marked(R,tau,r,direct)
        role = (r,tau[0],tau[1],tau[2])
        print(f"degree {d}, W factor degrees {degrees}; {qualified} Frobenius-fixed roles, one Gram zero")
        print(f"  role sha256={digest(role)}; marked zero={T==0}; marked sha256={digest([T])}")
        if T == 0:
            survivors.append(d)
            print(f"  surviving endpoint/cubic coefficients in the parameter power basis: {coordinates(role)}")
    if survivors:
        print(f"Screen unresolved, surviving parameter factor degrees: {survivors}")
    else:
        print("All three exact Gram residues contradict the cleared marked equation in the specified subcase.")


if __name__=="__main__":
    assert argv[1:] in ([],["direct"])
    direct = bool(argv[1:])
    pre,cmp = checked_preflight()
    K,fac = parameter_factors(pre,cmp,direct)
    screen(K,fac,cmp,direct)
