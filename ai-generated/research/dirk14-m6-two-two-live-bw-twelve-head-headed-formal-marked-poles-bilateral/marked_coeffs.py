"""Exact guarded marked-clock polynomials over Q[a]/D via two rational engines."""
from fractions import Fraction as Q
from hashlib import sha256
import json
import sys

def symbols(R):
    X=R([0,1]); q=X*X-4*X+1; d=5*X*X-14*X+5; gold=X*X-3*X+1
    s6=2*X**6-10*X**5+21*X**4-30*X**3+21*X*X-10*X+2
    a4=X**4-4*X**3+7*X*X-9*X+3
    b4=3*X**4-9*X**3+7*X*X-4*X+1
    y=-X*(X+1)/q
    u=-X*(X-2)*(X+1)*(2*X-1)/((X-1)**2*q)
    z=[R(1),X,y,u]
    v=[R(1),X**3*(X-2)/(1-2*X),X**3*(X-2)*(X+1)**2*d/q**4,
             X**3*(X-2)**3*(X+1)**2*(2*X-1)**2*d*s6/((X-1)**10*q**4)]
    # x, x-1, x+1, x-2, 2x-1, q2, d*, golden, sextic, u=x quartic, u=1 quartic.
    guard=[X,X-1,X+1,X-2,2*X-1,q,d,gold,s6,a4,b4]
    return z,v,guard

def make(direct, parent):
    sys.path.insert(0,str(parent))
    try:
        from direct_number import D,K
        from direct_rf import R as directR, gcd, quotient, mul, trim
    finally:
        sys.path.pop(0)

    if direct:
        R=directR
        PP=lambda p:tuple(p)
        GCD=gcd
        div=quotient
        multiply=mul
        coefficients=lambda p: p
        def basis(i):return (K(D[i+1:])*K([0,1])**i).p
    else:
        import flint as F
        def f(q):
            q=Q(q)
            return F.fmpq(q.numerator,q.denominator)
        def PP(p):
            return F.fmpq_poly([f(q) for q in p])
        def GCD(p,q):
            return p.gcd(q)
        def div(p,q):
            s,r=divmod(p,q)
            assert not r
            return s
        def multiply(p,q):
            return p*q
        def coefficients(p):
            return tuple(Q(str(c)) for c in p.coeffs())
        MOD=PP(D)
        def basis(i):
            ph=PP([0]*i+list(D[i+1:]))%MOD
            return coefficients(ph)

        class R:
            def __init__(self,p=0,q=None):
                if not isinstance(p,F.fmpq_poly):
                    p=PP(p if isinstance(p,(list,tuple)) else [p])
                q=PP([1]) if q is None else q
                assert q
                if not p:
                    self.p,self.q=p,PP([1])
                else:
                    d=p.gcd(q)
                    p,q=div(p,d),div(q,d)
                    self.p,self.q=p/q.leading_coefficient(),q/q.leading_coefficient()
            def other(self,o):return o if isinstance(o,R) else R(o)
            def __add__(self,o):
                o=self.other(o);return R(self.p*o.q+o.p*self.q,self.q*o.q)
            __radd__=__add__
            def __neg__(self):return R(-self.p,self.q)
            def __sub__(self,o):return self+-self.other(o)
            def __rsub__(self,o):return self.other(o)+-self
            def __mul__(self,o):
                o=self.other(o);return R(self.p*o.p,self.q*o.q)
            __rmul__=__mul__
            def __truediv__(self,o):
                o=self.other(o);return R(self.p*o.q,self.q*o.p)
            def __rtruediv__(self,o):return self.other(o)/self
            def __pow__(self,n):
                assert n>=0
                return R(self.p**n,self.q**n)

    z,v,guards=symbols(R)
    dexp=[
       [2,1,2,2,2,1,1,0,1,0,0],
       [4,1,2,3,1,1,1,0,1,0,0],
       [4,1,4,3,2,1,1,0,1,0,0],
       [4,0,4,5,4,1,1,0,0,0,0]]
    cexp=[
       [0,0,0,0,0,0,0,0,0,1,0],
       [0,0,0,0,0,0,0,0,0,0,1],
       [0,0,0,0,0,0,0,0,0,1,1],
       [0,5,0,0,0,0,0,0,0,0,0]]
    def monic(p):
        return div(p,PP([coefficients(p)[-1]]))
    def expected(exps):
        ans=R(1)
        for g,n in zip(guards,exps):ans*=g**n
        return monic(ans.p)
    base=[basis(n) for n in range(6)]
    out=[]
    for m in range(4):
        i,j,k=[n for n in range(4) if n!=m]
        def entry(l,n):return (z[l]/z[m])**n/v[l]
        rr=[]
        for n in range(6):
            bi,bj,bk=[entry(l,n) for l in [i,j,k]]
            if direct:
                # Independently subtract the two actual divided differences.
                C=((bk-bi)/(z[k]-z[i])-(bj-bi)/(z[j]-z[i]))*(z[j]-z[i])*(z[k]-z[i])
            else:
                C=(z[j]-z[i])*bk-(z[k]-z[i])*bj+(z[k]-z[j])*bi
            rr.append(C)
        den=PP([Q(1)])
        for l in rr:den=multiply(den,div(l.q,GCD(den,l.q)))
        assert den==expected(dexp[m])
        rr=[multiply(l.p,div(den,l.q)) for l in rr]
        cd=PP([])
        for l in rr:cd=GCD(cd,l)
        assert monic(cd)==expected(cexp[m])
        coef=list(map(coefficients,[div(l,cd) for l in rr]))
        pol=[]
        for j in range(max(map(len,coef))):
            row=[sum(coef[i][j]*base[i][k] for i in range(6) if
                     j<len(coef[i]) and k<len(base[i])) for k in range(6)]
            while row and not row[-1]:row.pop()
            pol.append(tuple(row))
        while pol and not pol[-1]:pol.pop()
        assert len(pol)-1==[17,17,18,18][m]
        out.append(pol)
    data=[[[str(c) for c in cx] for cx in row] for row in out]
    digest=sha256(json.dumps(data,separators=(",",":")).encode()).hexdigest()
    return D,out,digest,symbols(directR)
