#!/usr/bin/env python3
"""Held one residue rbar=56: harmonic and late poles with exact compensation."""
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
    assert sha256(b).hexdigest()=="0901c3fd2f051ee26b1f40082d33c893b114ceb120506a6b1e54b1e199aa6113"
    s = b.decode("utf-8")
    a,b = "p = 61\n","\ndef main():\n"
    assert s.count(a)==s.count(b)==1
    g = {}
    exec(compile(s[s.index(a):s.index(b)],str(path),"exec"),g)
    return [g[n] for n in ("P","iv","d5","solve")]

def main():
    P,iv,d5,solve = helper()
    X = P((0,1))
    t,r = 7,56
    A,B = d5(2*t)%p,d5(t)%p
    fr = r*r*(2-r)%p
    f = X**2*(2-X)
    hq = (4752*t**5-5280*t**4+1800*t**3-240*t*t+1)%p
    H0 = 2+(3-40*t)*X-2*hq*X**2-528*t**5*X**3
    kap = H0(r)*iv(3*A*fr)%p
    assert (A,B,fr,kap)==(42,0,53,15)
    H = H0-3*A*kap*f
    assert H[3]==0
    Qh = H.quo(X-r)*fr
    assert Qh.a==(9,51) and Qh(7)==0
    jh,eh,q2h = Qh[0],-Qh[1]%p,Qh(2)
    xi,gh = eh*iv(jh)%p,(-8*eh+3*jh)%p
    ah = 4*iv(A*fr)%p
    ar = ah*r%p
    Jh = ah*(X-r)
    D = -3*X-5+12*kap*(X-1)
    m = (X-1)/3+kap*(X-1)*(X-2)
    P0 = -4*d5(t*X)/(3*A)
    zh = -(D(2)+ar*gh*(xi-iv(r))*iv(4))*iv(ar*(1-2*xi))%p
    c,d = ar*(gh*iv(4)-2*zh)%p,(D[1]-ah*zh)%p
    Eh = ((2*zh-3*eh+3*jh*iv(2))*c+jh*d)%p
    ell = q2h*c*iv(Eh)%p
    assert (jh,eh,q2h,xi,gh,ah,zh,c,d,Eh,ell)==(9,10,50,35,8,53,16,20,0,5,17)
    Tstar = d*X**2-(2*d+xi*c)*X+c
    Trit = X**2-(2*d*iv(c)+xi)*X+d*iv(c)
    Z = zh*(X-2)+gh*iv(4)
    L = c*(4*zh*(X-2)+(gh-eh))/5  # h d pi Lc; h*chi reduces to zero
    assert Tstar.a==(20,32) and Trit==X*(X-35) and L.a==(29,12)

    qh = Qh/q2h
    cc = (15*iv(2)-3*eh*iv(q2h))%p
    R0 = f-4*(X-1)*qh
    R1 = ((X-1)*(-3*X*(3*X-7)/2+qh*(-3+cc*(X-2)))).quo(X-2)/3
    R2 = (X-1)*(3*X-7+qh)/3
    L1,L2 = -3*X/2,X-2
    Bh = (X-1)*Qh
    wh = X**2*(X-1)*(3*X-7)/3
    f1,f2 = X**2*(3-cc*(X-2))/(3*q2h),f/(3*q2h)
    assert f*R1+L1*wh==Bh*f1 and f*R2+L2*wh==Bh*f2
    assert P0-m*f-wh==(X-2)*Bh*Jh/12

    def rev(w,n):
        assert len(w.a)-1 <= n
        return P(w[n-i] for i in range(n+1))
    ZZ = rev(Z,1)
    assert (ZZ(0),ZZ(35))==(16,3)
    i0,i1 = solve(ZZ%Trit,X*ZZ%Trit,P(1),48)
    iz = i0+i1*X
    assert (iz*ZZ)%Trit==1
    V3 = (rev(f,3)+rev(Bh,3)*iz)%Trit
    G2 = (rev((X-2)*Jh/12,2)-rev(m,2)*iz)%Trit
    D0,D1,D2 = [z%Trit for z in (
        V3*(iz+4*iv(q2h)),rev(f1,3)+rev(R1,3)*iz+rev(L1,1)*G2,
        rev(f2,3)+rev(R2,3)*iz+rev(L2,1)*G2)]
    evs = [(v(0),v(35)*7**3%p) for v in (D0,D1,D2)]
    assert evs==[(36,37),(24,50),(57,8)]
    k,u = solve(P(evs[1]),P(evs[2]),P(evs[0]),26)
    assert (k,u)==(59,40)
    R,q = R0+k*R1+u*R2,k*L1+u*L2

    KV = (14-3*X**2-3*X)/12+((X-1)*(3*X-7+qh)).quo(X-2)/3
    Mp = 4*(X-1)/5-ell*(X-2)
    C0 = 2*X*(X-2)+12*ell*KV
    Ep = 4*ell*X**2/q2h+Jh*Mp
    G = 4*ell*X**2*D/q2h-C0*Jh
    LB = G[0]*iv(c)+X*(c*G[1]+(2*d+xi*c)*G[0])*iv(c)**2
    assert Tstar*LB==G
    assert (Ep.a,LB.a)==((14,53,48),(22,57))
    B10 = 3*jh*Ep+L*LB
    assert B10.a==(40,54,28)
    b = B10/B10[2]
    assert b==(X-1)*(X-45)
    I = 3*jh*Tstar+D*L
    N = f*I+L*Bh*Jh
    S = N**2-N*I*R-q*I*(P0*I-m*N)
    assert S(45)==18 and S(1)==0 and S.quo(X-1)(1)==14
    print("R56 compensated reciprocal old rows (24,57;36),(50,8;37); det 26")
    print("true B10 (40,54,28), roots 1 and 45; raw square at45 18, exact cut at1 14")
    print("EMPTY paid p61 tbar=7, rbar=56 chart")

if __name__ == "__main__":
    main()
