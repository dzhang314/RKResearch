#!/usr/bin/env python3
"""Ground-only p7 cross-ratio and Frobenius compatibility test."""
from hashlib import sha256
from pathlib import Path
import sys

P = 7
PINS = (
    ("dirk14-width-twenty-low-nineteen-ranktwo-first-four-p7-projective-ingress",
     "76ed05820691a1c3639c22455f8d26db79d6703305aacae166fb6de2ff00fcb7"),
    ("dirk14-width-twenty-low-nineteen-ranktwo-fourth-clock-forced",
     "2ebd08eba8bb2e14b6cf4538b7f0893eac44724fbb3add165843e02b6b064a67"),
)

class Poly(tuple):
    """Ascending coefficients, reduced and with no trailing zeros."""
    def __new__(cls, coeffs=()):
        if isinstance(coeffs, int):
            coeffs = (coeffs,)
        a = [c % P for c in coeffs]
        while a and not a[-1]:
            a.pop()
        return tuple.__new__(cls, a)

    def deg(self):
        return len(self)-1

    def __add__(self, b):
        b = Poly(b)
        return Poly((self[i] if i < len(self) else 0) +
                    (b[i] if i < len(b) else 0)
                    for i in range(max(len(self),len(b))))

    __radd__ = __add__

    def __neg__(self):
        return Poly(-c for c in self)

    def __sub__(self, b):
        return self + (-Poly(b))

    def __rsub__(self, b):
        return Poly(b) + (-self)

    def __mul__(self, b):
        b = Poly(b)
        if not self or not b:
            return Poly()
        a = [0]*(len(self)+len(b)-1)
        for i,x in enumerate(self):
            for j,y in enumerate(b):
                a[i+j] += x*y
        return Poly(a)

    __rmul__ = __mul__

    def __pow__(self, n):
        assert n >= 0
        a, b = Poly(1), self
        while n:
            if n % 2:
                a = a*b
            n //= 2
            if n:
                b = b*b
        return a

    def __divmod__(self, b):
        b = Poly(b)
        assert b
        if self.deg() < b.deg():
            return Poly(), self
        q, a = [0]*(self.deg()-b.deg()+1), list(self)
        inv = pow(b[-1], -1, P)
        for k in range(len(q)-1,-1,-1):
            q[k] = a[k+b.deg()]*inv % P
            for j,c in enumerate(b):
                a[j+k] = (a[j+k]-q[k]*c) % P
        Q, R = Poly(q), Poly(a)
        assert R.deg() < b.deg() and Q*b+R == self
        return Q, R

    def __mod__(self, b):
        return divmod(self,b)[1]

def exact(a,b):
    q,r = divmod(a,b)
    assert not r
    return q

def xgcd(a,b):
    A, B = a, b
    s,t,u,v = Poly(1),Poly(),Poly(),Poly(1)
    while b:
        q,r = divmod(a,b)
        a,b = b,r
        s,u = u,s-q*u
        t,v = v,t-q*v
    assert a
    c = pow(a[-1],-1,P)
    g,s,t = c*a,c*s,c*t
    assert g[-1]==1 and s*A+t*B==g and not A%g and not B%g
    return g

def frobenius(f):
    if not f:
        return f
    out=[0]*(P*f.deg()+1)
    for i,c in enumerate(f):
        out[P*i]=c
    return Poly(out)

def modpow(a, n, b):
    r=Poly(1)%b
    a=a%b
    while n:
        if n%2:
            r=(r*a)%b
        a=(a*a)%b
        n//=2
    return r

def main():
    assert len(sys.argv)==2 and not sys.flags.optimize
    root=Path(sys.argv[1])
    for name,digest in PINS:
        assert sha256((root/name/"SHA256SUMS").read_bytes()).hexdigest()==digest,name
    g=Poly([0,1])
    dn=6-g
    vn=g*g
    en=(1-g)*dn+vn
    Dn=g*g*dn-4*vn
    xn=2*(2*g-3)*(9-7*g)
    xd=3*(5*g-6)*(2-g)
    rn=xn*xn*dn-g*xn*xd*dn+vn*xd*xd
    mn=-rn*en
    md=(xn-xd)**2*dn*Dn
    assert mn.deg()<=8 and md.deg()<=8 and md
    vals=tuple(sorted({j*(1-j)%P for j in range(2,P)}))
    assert vals==(1,2,5)
    cross=Poly(1)
    cfs=[]
    for j in vals:
        factor=mn-j*md
        assert factor,("uninformative identically zero cross factor",j)
        cfs.append(factor)
        cross=cross*factor
    assert cross.deg()<=24

    sn=(g-2)*dn
    An=(Dn*dn)**3
    betaD=en**7
    betaN=pow(2,-1,P)*(frobenius(sn)-An*sn)
    assert betaD==frobenius(en) and frobenius(sn)==sn**7
    Bn=betaN
    Bd=2*(betaN+betaD)
    Un=Bn*Bd*en**6-An*(Bd-Bn)*(Bd-2*Bn)
    assert Un==2*(Bn*(Bn+betaD)*en**6-An*betaD*(Bn+2*betaD))
    assert max(Bn.deg(),Bd.deg())<=14 and Un.deg()<=40
    compat=Bn**6 * Bd**8 * en**42 - frobenius(Un)
    assert frobenius(Un)==Un**7 and compat.deg()<=280
    raw=xgcd(cross,compat)
    guards=(
        ("gamma",g),("6-gamma",dn),("pair-versus-third",en),
        ("distinct-pair",Dn),("fourth-denominator",xd),
        ("fourth-versus-third",xn-xd),("fourth-versus-pair",rn),
        ("B-denominator",Bd),("B-nonzero",Bn),
        ("B-not-one",Bd-Bn),("B-not-half",Bd-2*Bn),("U-nonzero",Un),
    )
    assert all(f for _,f in guards)
    remaining=raw
    ledger=[]
    product=Poly(1)
    removed=Poly(1)
    for name,f in guards:
        product=product*f
        while remaining.deg()>0:
            h=xgcd(remaining,f)
            if h.deg()==0:
                break
            remaining=exact(remaining,h)
            removed=removed*h
            ledger.append((name,tuple(h)))
            assert len(ledger)<=raw.deg()<=24
    assert removed*remaining==raw
    assert xgcd(remaining,product)==Poly(1)
    check=xgcd(raw,modpow(product,raw.deg(),raw))
    assert check==removed
    print("p7 unordered cross factors",list(zip(vals,map(tuple,cfs))))
    print("cleared compatibility degree",compat.deg(),"coefficients",tuple(compat))
    print("unsaturated gcd",tuple(raw))
    print("exact guard removal ledger",ledger)
    print("guard-surviving gcd",tuple(remaining))

if __name__=="__main__":
    main()
