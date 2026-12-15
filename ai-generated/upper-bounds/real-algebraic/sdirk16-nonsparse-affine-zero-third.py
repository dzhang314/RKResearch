#!/usr/bin/env python3
"""Exact zero-third-old-defect exception for the affine old pair."""
from pathlib import Path
from runpy import run_path

assert __debug__
base = Path(__file__).resolve().parent
ap = run_path(str(base / "sdirk16-nonsparse-affine-old-pair.py"))
old_data = ap["old_data"]
p = ap["p"]
Ball, one, zero, M, hull, mul, add, peval, RT, xp, mu, sep, margin, cover = (
    p[k] for k in ("Ball", "one", "zero", "M", "hull", "mul", "add",
                   "peval", "RT", "xp", "mu", "sep", "margin", "cover")
)
JN = p["prior"]["JN"]

def root_quotient(P, b):
    Q = [P[-1]]
    for u in P[-2:0:-1]:
        Q.append(u+b*Q[-1])
    assert (P[0]+b*Q[-1]).contains0()
    return Q[::-1]

def terminal_project(old, w):
    W = hull(old+[w])
    D = mu(W)
    T = M([zero]+D)/sep(M(D))
    N = mul(W,xp(T))
    return T,M([zero]+N)/sep(M(N))

def second_cut(old,K,C,z,w,T,tau):
    b = old[2]
    sites = old+[w,T,tau]
    for i,x in enumerate(sites):
        for y in sites[:i]:
            sep(x-y)
    uw = sep(-peval(mu(K),w)/sep(peval(C,w)))
    Q = hull(old)
    Q2 = hull(old[:2])
    Qw = sep(peval(Q,w))
    lam = uw*sep(M(hull(old+[T,tau])))
    R = RT(T)
    rb = sep(peval(R,b))
    def u(x):
        j = next(i for i,y in enumerate(sites) if y is x)
        return lam/sep(M(hull([y for i,y in enumerate(sites) if i!=j])))
    uz = u(z)
    Vz = sep(peval(K,z)-uz)
    Vw = sep(peval(K,w)-uw)
    tap = -peval(C,z)*Vz/Vw
    JQ = JN(Q)
    JQb = peval(JQ,b)
    vv = []
    for x in old[:2]:
        gx = sep(peval(K,x))
        vv.append(-peval(JQ,x)/gx+JQb*(1-gx/u(x))*peval(R,x)/(rb*gx))
    slope = (vv[1]-vv[0])/sep(old[1]-old[0])
    p0 = vv[0]-slope
    theta = (Qw-peval(JQ,w)-uw*(p0+slope*w))/sep(uw*peval(Q2,w))
    return peval(JQ,z)+uz*(p0+slope*z+theta*peval(Q2,z))-tap*Qw

def verify():
    aa = cover([Ball.fromval(c) for c in (-17,39,-24,4)], 120)
    assert len(aa) == 3
    out = []
    for a in aa:
        old = [one,a,2*a-1]
        b = old[2]
        K,C = old_data(a)
        for x in old:
            sep(peval(C,x))
        gamma = sep(K[2]*(C[1]+one/3))
        assert peval(K,b).contains0()
        for j,z in enumerate(old):
            Cz = sep(peval(C,z))
            if j<2:
                ww = [z-2+1/Cz]
            else:
                Q2b = (b-1)*(b-a)
                P = add(mul([1+(b-2)*Cz,-Cz],root_quotient(mu(K),b)),[-gamma*Q2b])
                ww = cover(P,110)
                assert len(ww) == 3
            for w in ww:
                T,tau = terminal_project(old,w)
                out.append(second_cut(old,K,C,z,w,T,tau))
    assert len(out) == 15 and min(map(margin,out)) > Ball.unit//128
    print("Affine zero third old defect: all 15 second-row primitive cuts pass; margin > 2^-7.")

if __name__ == "__main__":
    verify()
