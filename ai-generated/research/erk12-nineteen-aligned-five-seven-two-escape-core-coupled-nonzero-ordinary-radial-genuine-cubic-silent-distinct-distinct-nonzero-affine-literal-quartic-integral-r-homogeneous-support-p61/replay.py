#!/usr/bin/env python3
"""Held fixed-place F61 homogeneous old-square support; no F reconstruction."""
import resource
resource.setrlimit(resource.RLIMIT_CPU, (4, 5))
resource.setrlimit(resource.RLIMIT_AS, (256 << 20, 256 << 20))
from flint import __version__, fmpz_mod_poly, fmpz_mod_poly_ctx

assert __version__ == "0.9.0"
p = 61
C = fmpz_mod_poly_ctx(p)
Z, ONE = C([0]), C([1])

def iv(n):
    return pow(n, -1, p)

def cc(c):
    return c if isinstance(c, fmpz_mod_poly) else C([int(c) % p])

def cap(f, n):
    assert f.degree() <= n
    return f

def exact_quo(a, b):
    assert b != Z
    q, w = divmod(a, b)
    assert w == Z and b*q == a
    return q

def coef(a, i):
    return int(a[i]) if a.degree() >= i else 0

def wire(a):
    return bytes(int(c) for c in a.coeffs()).hex() if a != Z else "-"

class XPoly:
    """Polynomial in X with F61[R] coefficients; only explicit scalar scaling."""
    def __init__(self, cs):
        cs = list(cs)
        while cs and cs[-1] == Z:
            cs.pop()
        assert len(cs) <= 11
        self.cs = tuple(cs)

    def __getitem__(self, i):
        return self.cs[i] if i < len(self.cs) else Z

    def degree(self):
        return len(self.cs)-1

    def __add__(self, b):
        if isinstance(b, int):
            b = XPoly([cc(b)])
        return XPoly(self[i]+b[i] for i in range(max(len(self.cs),len(b.cs))))

    __radd__ = __add__

    def __neg__(self):
        return XPoly(-c for c in self.cs)

    def __sub__(self, b):
        return self+(-b)

    def __rsub__(self, b):
        return (-self)+b

    def __eq__(self, b):
        return self.cs == b.cs

    def s(self, c):
        c = cc(c)
        return XPoly(c*a for a in self.cs)

    def __mul__(self, b):
        if not self.cs or not b.cs:
            return X0
        a = [Z]*(len(self.cs)+len(b.cs)-1)
        for i,x in enumerate(self.cs):
            for j,y in enumerate(b.cs):
                a[i+j] = a[i+j]+x*y
        return XPoly(a)

    def shift(self, n):
        return XPoly([Z]*n+list(self.cs)) if self.cs else X0

    def rev(self, n):
        assert self.degree() <= n
        return XPoly(self[i] for i in reversed(range(n+1)))

    def rc(self, n):
        for a in self.cs:
            cap(a, n)
        return self

X0 = XPoly([])
X1 = XPoly([ONE])
X = XPoly([Z,ONE])
XM1, XM2 = X-1, X-2
F = X*X*(2-X)
P0 = XPoly(cc(c) for c in (1,43,24,7,1,46))
assert [coef(P0[i],0) for i in range(6)] == [
    (-4*d*7**i*iv(3*42)) % p for i,d in enumerate((-1,20,-120,300,-330,132))]
L1, L2 = X.s(-3*iv(2)), XM2

def xp0(c):
    return XPoly([cc(c)])

def pseudo(a,b,m,n,rm_bound,qm_bound):
    assert a.degree() <= m and b.degree() == n and 1 <= n <= m
    d = b[n]
    q,r = X0,a
    for k in reversed(range(m-n+1)):
        v = r[k+n]
        q = q.s(d)+xp0(v).shift(k)
        r = r.s(d)-b.s(v).shift(k)
        assert r.degree() < k+n
    assert q*b+r == a.s(d**(m-n+1))
    return q.rc(qm_bound),r.rc(rm_bound)

def monic_linear_cut(a):
    q,r = pseudo(a,XM2,4,1,4,4)
    assert r == X0
    return q

def det(a,b):
    return a[0]*b[1]-a[1]*b[0]

def frame(R, reciprocal):
    # Only homogeneous F61[R] representations; no variable scalar inverse.
    z = 2-R
    fR = R**2*z
    h = 2+28*R-14*R**2
    qp = 2*R**2                     # h times Q(2)
    j = -2*R*z                      # h times j_true
    e = 2*h-2*R                     # h times e_true
    gam = 4*h+4*R+6*R**2
    zet = 27-11*R-(14*iv(3))*z*z    # h times zeta
    c0 = (19*iv(2))*R-22
    c, cx = R*z*c0, R*c0            # fR times c_true and xi*c_true
    d = 3*(h-zet)-6*fR              # fR times secant d_true
    if not reciprocal:
        assert R == cc(28) and c == Z and d == cc(49)
        assert all(v != Z for v in (fR,h,qp,j))
    b = 2*d+cx
    Q = XPoly([j,-e,h])
    T = XPoly([c,-b,d])
    Zs = XM2.s(zet)+xp0(gam*iv(4))
    Vz = F*Zs+(X*XM1)*Q
    D = XPoly([-3*h-2*fR,3*h-6*fR])
    m = XM1.s(fR*iv(3))+(XM1*XM2).s((h-fR)*iv(4))
    a = XPoly([-3*h*R,3*h])
    L = (XM2.s(4*zet)+xp0(gam+2*h-e)).s(c*iv(5))-XM1.s(4*iv(5)*(c*h-3*iv(2)*j*d))
    E = (2*zet-3*e+3*iv(2)*j+4*h)*c+j*d
    Mp = XM1.s(4*iv(5)*E)-XM2.s(qp*c)
    KV = (14-X.s(3)-(X*X).s(3)).s(qp*iv(12))
    KV += monic_linear_cut(XM1*((X.s(3)-7).s(qp)+Q)).s(iv(3))
    C0 = (X*XM2).s(2*E)+KV.s(12*c)
    Ep = (X*X).s(4*h*fR*c)+a*Mp
    Cplus = C0.s(fR)+D*Mp
    Hplus = (F*Cplus).s(h)+XM1*Q*Ep
    Dg = T.s(3*j*fR)+D*L
    Hg = (F*Dg).s(h)+L*XM1*Q*a
    G = (X*X*D).s(4*h*c)-C0*a
    if reciprocal:
        LB = XPoly([c*G[0], c*G[1]+b*G[0]])
        assert T*LB == G.s(c*c)       # exact quotient identity before evaluating R
        B10 = Ep.s(3*j*c*c)+L*LB
    else:
        LB = XPoly([d*G[2]+b*G[3],d*G[3]])
        assert T*LB == G.s(d*d)
        B10 = Ep.s(3*j*d*d)+L*LB
    B10.rc(16)
    assert B10.degree() <= 2

    q4 = qp*qp
    R0 = F.s(q4)-(XM1*Q).s(4*qp)
    R1 = monic_linear_cut(XM1*((X*(X.s(3)-7)).s(-3*iv(2)*q4)
         + Q*(XM2.s(15*iv(2)*qp+3*(4*h-e))-xp0(3*qp)))).s(iv(3))
    R2 = (XM1*((X.s(3)-7).s(qp)+Q)).s(qp*iv(3))
    assert all(v.degree() <= 3 for v in (R0,R1,R2))
    Wz = (P0*Zs).s(fR)-m*Vz
    E0 = (Vz*Vz).s(R**4*z)-(Vz*Zs*R0).s(z*iv(4))
    U = (Vz*Zs*R1).s(z*iv(4))+(L1*Zs*Wz).s(R**2)
    V = (Vz*Zs*R2).s(z*iv(4))+(L2*Zs*Wz).s(R**2)
    rt = T.rev(2) if reciprocal else T
    ev,a1,a2 = [pseudo(v.rev(8) if reciprocal else v,rt,8,2,32,32)[1]
                for v in (E0.rc(9),U.rc(9),V.rc(9))]
    od,kd,ud = cap(det(a1,a2),60),cap(det(ev,a2),60),cap(det(a1,ev),60)
    Rs,qs = R0.s(od)+R1.s(kd)+R2.s(ud), L1.s(kd)+L2.s(ud)
    old = XM1*Q*T
    cut = old.rev(5) if reciprocal else old
    outs = []
    for I,H in ((Dg.s(h),Hg),(Cplus.s(h),Hplus)):
        S = ((H*H).s(z*q4*od)-(H*I*Rs).s(z)
             -(qs*I*((P0*I).s(fR)-m*H)).s(4*R**2)).rc(85)
        quo,rem = pseudo(S.rev(10) if reciprocal else S,cut,10,5,115,110)
        assert rem == X0
        outs.append(quo.rev(5) if reciprocal else quo)
    return B10,outs,(d,E,od,c),(fR,h,qp,j)

def norm(b,s):
    assert b.degree() == 2 and s.degree() <= 5
    a = b[2]
    _,u = pseudo(s,b,5,2,180,180)
    v,w = u[0],u[1]
    n = cap(a*v*v-b[1]*v*w+b[0]*w*w,376)
    return cap(exact_quo(n,a**4),300)

def fixed_r28(B,ss,gs,basics):
    d,E,od,c = (coef(x,0) for x in gs)
    assert c == 0 and d == 49 and all(x != Z for x in basics)
    pp = [C([coef(v[i],0) for i in range(n+1)]) for v,n in ((B,2),(ss[0],5),(ss[1],5))]
    nz = [a for a in pp if a != Z]
    joint = Z if not nz else nz[0]
    for a in nz[1:]:
        joint = joint.gcd(a)
    infinity = all(f.degree() < n for f,n in zip(pp,(2,5,5)))
    print("R28 forward degrees",*[f.degree() for f in pp],"d,E,old-pivot",d,E,od,
          "finite",wire(joint),"infinity",int(infinity))
    return int(joint == Z or joint.degree() > 0 or infinity)

def split_gcd(g, bad):
    if g == Z:
        return Z,[]
    removed = []
    while True:
        x = g.gcd(bad)
        if x.degree() == 0:
            return g*iv(coef(g,g.degree())),removed
        removed.append(wire(x))
        g = exact_quo(g,x)

def report_factors(g, B, ss, gs):
    if g.degree() > 100:
        print("OPEN factor cap; exact polynomial retained",wire(g))
        return
    unit,ft = g.factor()
    rebuilt = cc(unit)
    for j,n in ft:
        assert j.degree() > 0 and j.is_irreducible() and n >= 1
        rebuilt *= j**n
    assert rebuilt == g
    d,E,od,c = gs
    for j,n in sorted(ft,key=lambda q:(q[0].degree(),wire(q[0]))):
        zero = [name for name,a in (("d",d),("E",E),("old-square",od),("B2",B[2]))
                if a % j == Z]
        if all(B[i] % j == Z for i in range(3)):
            zero.append("all-B")
        for i,v in enumerate(ss):
            if all(v[k] % j == Z for k in range(6)):
                zero.append("all-square-"+str(i))
        print("OPEN factor",j.degree(),n,wire(j), "drops",",".join(zero) or "-")

def main():
    R = C([0,1])
    B, ss, guards, basics = frame(R,True)
    assert [coef(B[i],16) for i in range(3)] == [3,2,3]
    topD = (48**2 * 21**14 * (-iv(34)**7) * 2**2 * 13) % p
    assert guards[2].degree() == 60 and coef(guards[2],60) == topD == 39
    n0,n1 = [norm(B,s) for s in ss]
    omega = (-4*topD*44**2*19**6*iv(38)) % p
    topN = (3**5 * omega**2 * 4 * iv(11)) % p
    assert omega == 2 and n0.degree() == 300 and coef(n0,300) == topN == 54
    bad = R*(R-2)*(R-7)*(R-56)*(R-28)
    joint = n0.gcd(n1)
    good, removed = split_gcd(joint,bad)
    print("p61 tbar=7 exact first projection degree/leader",n0.degree(),int(n0[300]))
    print("norm2 degree",n1.degree(),"raw joint",joint.degree(),
          "reciprocal-chart joint",good.degree(),"separated factors",removed)
    print("OPEN initial denominator residues 0 2 7 56")
    report_factors(good,B,ss,guards)
    try:
        r28open = fixed_r28(*frame(cc(28),False))
    except AssertionError:
        print("OPEN R28 forward construction or guard")
        return
    print("R28 status", "OPEN" if r28open else "EMPTY")

if __name__ == "__main__":
    main()
