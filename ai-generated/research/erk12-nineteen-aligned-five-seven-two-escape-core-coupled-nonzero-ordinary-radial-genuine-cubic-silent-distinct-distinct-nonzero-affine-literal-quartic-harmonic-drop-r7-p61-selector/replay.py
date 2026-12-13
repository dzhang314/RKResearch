#!/usr/bin/env python3
"""Held one residue rbar=7: harmonic-pole original square, no projections."""
from hashlib import sha256
from pathlib import Path
import resource

resource.setrlimit(resource.RLIMIT_CPU, (2, 3))
resource.setrlimit(resource.RLIMIT_AS, (128 << 20, 128 << 20))
p = 61

def helper():
    path = Path(__file__).resolve().parent.parent/"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-literal-quartic-reciprocal-integrality-p61"/"replay.py"
    with path.open("rb") as f:
        b = f.read(8193)
    assert len(b) <= 8192
    assert sha256(b).hexdigest() == "0901c3fd2f051ee26b1f40082d33c893b114ceb120506a6b1e54b1e199aa6113"
    s = b.decode("utf-8")
    a,b = "p = 61\n","\ndef main():\n"
    assert s.count(a) == s.count(b) == 1
    g = {}
    exec(compile(s[s.index(a):s.index(b)],str(path),"exec"),g)
    return [g[n] for n in ("P","iv","d5","solve","irreducible_monic_quadratic")]

def main():
    P,iv,d5,solve,irreducible = helper()
    X = P((0,1))
    t,r = 7,7
    A,B = d5(2*t) % p,d5(t) % p
    fr = r*r*(2-r) % p
    f = X**2*(2-X)
    hc = (4752*t**5-5280*t**4+1800*t**3-240*t*t+1) % p
    H0 = 2+(3-40*t)*X-2*hc*X**2-528*t**5*X**3
    kap = H0(r)*iv(3*A*fr) % p
    assert (A,B,fr,kap) == (42,0,60,15)
    H = H0-3*A*kap*f
    assert H[3] == 0
    Qh = H.quo(X-r)*fr
    assert Qh.a == (9,14) and Qh(56) == 0
    jh,eh,q2h = Qh[0],-Qh[1] % p,Qh(2)
    xi,gh = eh*iv(jh) % p,(-8*eh+3*jh) % p
    ah = 4*iv(A*fr) % p
    ar = ah*r % p
    Jh = ah*(X-r)                   # J1/h, not J1
    D = -3*X-5+12*kap*(X-1)
    m = (X-1)/3+kap*(X-1)*(X-2)
    P0 = -4*d5(t*X)/(3*A)
    zh = -(D(2)+ar*gh*(xi-iv(r))*iv(4))*iv(ar*(1-2*xi)) % p
    c,d = ar*(gh*iv(4)-2*zh) % p,(D[1]-ah*zh) % p
    pi = c*iv(d) % p
    ch = -3*jh*iv(2*pi) % p
    Eh = ((2*zh-3*eh+3*jh*iv(2))*c+jh*d) % p
    ell = q2h*c*iv(Eh) % p
    assert (jh,eh,q2h,xi,gh,ah,zh,c,d,pi,ch,Eh,ell) == (
        9,47,37,12,17,58,57,2,43,27,30,55,8)
    T = X**2-(2+xi*pi)*X+pi
    Z = zh*(X-2)+gh*iv(4)
    L = pi*((4*zh*(X-2)+(gh-eh))/5-4*ch*(X-1)/5)
    assert T.a == (27,40,1) and Z.a == (58,57) and L.a == (0,22)
    irreducible(T,28)

    qh = Qh/q2h
    R0 = f-4*(X-1)*qh
    R1 = ((X-1)*(-3*X*(3*X-7)/2+qh*(-3+(P(15)/2+P(-3*eh)/q2h)*(X-2)))).quo(X-2)/3
    R2 = (X-1)*(3*X-7+qh)/3
    rhs = (f*Z+X*(X-1)*Qh) % T
    v0,v1 = solve(Z % T,X*Z % T,rhs,22)
    V = v0+v1*X
    W = (P0-m*V) % T
    assert (V.a,W.a) == ((47,2),(53,60))
    L1,L2 = -3*X/2,X-2
    rhs = (V*V-V*R0) % T
    a,b = (V*R1+L1*W) % T,(V*R2+L2*W) % T
    assert (rhs.a,a.a,b.a) == ((43,4),(57,30),(13,10))
    k,u = solve(a,b,rhs,58)
    assert (k,u) == (57,49)
    R,q = R0+k*R1+u*R2,k*L1+u*L2

    KV = (14-3*X**2-3*X)/12+((X-1)*(3*X-7+qh)).quo(X-2)/3
    Mp = 4*(X-1)/5-ell*(X-2)
    C0 = 2*X*(X-2)+12*ell*KV
    Ep = 4*ell*X**2/q2h+Jh*Mp     # original E_p/h
    LB = (4*ell*X**2*D/q2h-C0*Jh).quo(T)
    assert (KV.a,Ep.a,LB.a) == ((19,48,15),(2,35,4),(25,3))
    B10 = 3*jh*Ep+L*LB
    assert B10.a == (54,31,52)
    b = B10/B10[2]
    assert b.a == (55,44,1)
    irreducible(b,8)
    I = 3*jh*T+D*L
    N = f*I+L*(X-1)*Qh*Jh
    assert [(a % b).a for a in (P0,m,q,R,I,N)] == [
        (26,9),(18,7),(24,55),(34,6),(38,44),(35,15)]
    S = N**2-N*I*R-q*I*(P0*I-m*N)
    assert (S % b).a == (18,16)
    print("R7 d/c/pi 43/2/27; scaled ell denominator 55; safe old determinant 58")
    print("true B10 (54,31,52), irreducible discriminant 8; undivided square (18,16)")
    print("EMPTY paid p61 tbar=7, rbar=7 chart")

if __name__ == "__main__":
    main()
