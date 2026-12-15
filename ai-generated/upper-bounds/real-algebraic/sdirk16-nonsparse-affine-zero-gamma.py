#!/usr/bin/env python3
"""Exact vanishing-cubic-coefficient exception for the affine old pair."""
from pathlib import Path
from runpy import run_path

assert __debug__
base = Path(__file__).resolve().parent
ap = run_path(str(base / "sdirk16-nonsparse-affine-old-pair.py"))
p = ap["p"]
Ball, one, zero, M, hull, mul, add, scale, peval, RT, xp, mu, sep, margin, cover = (
    p[k] for k in ("Ball", "one", "zero", "M", "hull", "mul", "add",
                   "scale", "peval", "RT", "xp", "mu", "sep", "margin", "cover")
)
R0, R1, R2, JN = (p["prior"][k] for k in ("R0", "R1", "R2", "JN"))

def project(old, w):
    P = hull(old+[w])
    D = mu(P)
    T = M([zero]+D)/sep(M(D))
    N = mul(P,xp(T))
    return T,M([zero]+N)/sep(M(N))

def residual(K,kdd,old,c,w,T,tau,t,chi):
    sites = old+[w,T,tau]
    for i,x in enumerate(sites):
        for y in sites[:i]:
            sep(x-y)
    R = RT(T)
    Dw = sep(M(hull(old+[T,tau])))
    result = Dw*chi*sep(peval(R,c))
    tail = hull([T,tau])
    for i,x in enumerate(old):
        Qi = hull([y for j,y in enumerate(old) if i!=j])
        gx = sep(peval(K,x))
        Ni = M(mul(Qi,tail))
        qd = sep(peval(Qi,x))
        result -= peval(R,x)/qd*(Dw*(kdd-t*peval(Qi,w))/gx+Ni)
    return result

def verify():
    out = []
    for linear in (False,True):
        if linear:
            c,w0,old = 2*one,4*one,[one,2*one,3*one]
            K,C,kdd = [zero,one/2],[one,-one/2],one/2
            L = [-30*one,8*one]
        else:
            c,w0,old = one,7*one,[one,3*one,5*one]
            K,C,kdd = [one/2],[one,-one],zero
            L = [-190*one,58*one]
        gc = sep(peval(K,c))
        Q = hull(old)
        E0 = [M(mu([zero]+Q)),-M(mu(Q))]
        E1 = [M([zero]+mu([zero]+Q)),-M([zero]+mu(Q))]
        E00,E01,E11 = mul(E0,E0),mul(E0,E1),mul(E1,E1)
        def Rh(x):
            return add(scale(E00,peval(R0,x)),scale(E01,peval(R1,x)),
                       scale(E11,peval(R2,x)))

        T,tau = project(old,w0)
        out.append(residual(K,kdd,old,c,w0,T,tau,zero,zero))
        JF,JQ = JN(mul(xp(c),K)),JN(Q)
        for j in old:
            if (j-c).lo == (j-c).hi == 0:
                continue
            Jj = peval(JF,j)-(j-c)*peval(K,j)
            Jc = peval(JF,c)
            H1 = add(scale(L,Jj),scale(xp(w0),-peval(JQ,j)))
            H2 = add(scale(L,Jc),scale(xp(w0),-peval(JQ,c)))
            H = add(mul(H1,Rh(c)),scale(mul(H2,Rh(j)),-1))
            ww = cover(H,110)
            assert len(ww) == 3
            for w in ww:
                T,tau = project(old,w)
                t = (w-w0)/(sep(w-c)*sep(peval(L,w)))
                A = 1+(w-c-2)*peval(C,w)
                chi = -A*t/gc
                out.append(residual(K,kdd,old,c,w,T,tau,t,chi))
    assert len(out) == 14 and min(map(margin,out)) > Ball.unit//(1<<14)
    print("Affine zero cubic coefficient: 2 first-fresh and 12 first-old cuts, margin > 2^-14.")

if __name__ == "__main__":
    verify()
