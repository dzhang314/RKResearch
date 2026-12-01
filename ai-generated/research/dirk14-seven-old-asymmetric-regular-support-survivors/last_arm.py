"""Exact isolated signed-fourth polynomial and last-arm quotient on its algebra."""
from projective import *
import sympy as S
from sympy.polys.rings import ring
from itertools import combinations

def scalar_stage():
    D,Q,P,th,n,den,g=calc()
    B=[-O,Z,O];Y=[Z,Z,O]
    J0=scale(prod(B,B,[O-3*a,Z,2*O]),-q(1,12))
    J1=[Z,Z,Z,-a/3,Z,(1+a)/5,Z,-O/7]
    m=sum(J1,Z)
    K0=-I(prod(P,J0))
    K1=I(prod(P,add([m],scale(J1,-O))))
    H=n[0]*K1-n[3]*K0
    A=429*a**3-441*a**2+155*a-15
    guard=den*D*P[0]
    while (g:=H.gcd(guard)) and not g.is_constant():H=ex(H,g)
    H=divmod(H,A)[1]
    h0,h1=[divmod(n[i],A)[1]for i in (0,3)]
    Tn=divmod(den,A)[1]
    assert H.degrees()[2]==h0.degrees()[2]==h1.degrees()[2]==0
    return D,Q,P,th,n,den,A,H,K0,K1

def run():
    data=scalar_stage()
    D,Q,P,th,n,den,A,H,K0,K1=data
    av,rv,tv=S.symbols("a r t")
    sy=lambda f: sum((S.Rational(str(c))*av**i*rv**j*tv**k for (i,j,k),c in f.terms()),start=S.Integer(0))
    eq=S.groebner([sy(A),sy(H)],av,rv,domain=S.QQ)
    assert len(eq.polys)==2
    nr=S.Poly(eq.polys[1].as_expr(),rv,domain=S.QQ)
    aa=S.Poly(-eq.polys[0].as_expr().subs(av,0),rv,domain=S.QQ)
    assert eq.polys[0].degree(av)==1
    assert nr.degree()==15 and nr.is_irreducible
    ap=S.Poly(sy(A).subs(av,aa.as_expr()),rv,domain=S.QQ)
    assert not ap.rem(nr)
    print("Forced early cubic, exact signed-fourth norm of degree 15.")
    return data,nr,aa


from fractions import Fraction as Q

def trim_guard(F,G):
    F=F.monic()
    while (z:=F.gcd(G)).degree()>0:F=F.exquo(z)
    return F


def stage():
    data,nr,aa=run()
    D,Q5,P,th,n,den,C,H,K0,K1=data
    K=S.QQ.algebraic_field(S.CRootOf(nr,0))
    F,U=ring("U",K)
    ka=K.zero
    for q0 in aa.all_coeffs():ka=ka*K.unit+K.convert(q0)
    R0=K.unit
    assert K.mod.degree()==15
    ap=[K.one];rp=[K.one]
    degrees=[max(v.degrees()[i]for v in [D,*Q5,*P,*th,*n,den,K0,K1]) for i in (0,1)]
    for i in range(max(degrees)+1):
        ap.append(ap[-1]*ka)
        rp.append(rp[-1]*R0)
    def get(f):
        a={}
        for (i,j,k),b in f.terms():
            a[k]=a.get(k,K.zero)+ap[i]*rp[j]*K.from_sympy(S.Rational(str(b)))
        assert not any(v for i,v in a.items()if i>1),f.degrees()
        return a.get(0,K.zero),a.get(1,K.zero)
    d,p=get(D)
    assert d and not p
    c0,c0p=get(n[0])
    c1,c1p=get(n[3])
    assert c0 and c1 and not c0p and not c1p
    du,dv=get(den)
    k0,k1=get(K0)
    w0,w1=get(P[0])
    p00,p01=get(K1)
    assert c0*p00==c1*k0 and c0*p01==c1*k1
    def coeffs(ls,n):
        return [F.from_dict({(i,):get(c)[j]for i,c in enumerate(ls)})for j in range(n)]
    Q0,Q1=coeffs(Q5,2)
    assert Q0.degree()==5 and Q1 and Q0.gcd(Q1)==F.one
    h0,h1=coeffs(th,2)
    f0=-Q0
    f1=Q1
    Dd=du*f1+dv*f0
    Kk=k0*f1+k1*f0
    Pw=w0*f1+w1*f0
    Hh=h0*f1+h1*f0
    pol=(3*U+2)*Kk*Dd*d-(U+1)**2*(U-2)*Hh*Pw*c0
    assert pol
    assert pol.degree()==11
    g=f1*Dd*Pw*Hh*U*(U*U-1)*(U*U-ka)*(U-R0)*(3*U+2)
    pol=trim_guard(pol,g)
    assert pol.degree()==5 and pol.gcd(g)==F.one
    print("All last-arm guards retained; signed last-arm quintic.")
    return K,nr,ka,pol,Q0,Q1


def embed(K,nr):
    co=[Q(str(v))for v in nr.all_coeffs()]
    def value(p,x):
        q=Q(0)
        for z in p:q=q*x+z
        return q
    ans=[]
    for (ab,m) in nr.intervals(eps=S.Rational(1,10**12)):
        L,R=map(lambda x:Q(str(x)),ab)
        sg=(value(co,L)>0)
        assert sg!=(value(co,R)>0)
        A=[L,R,sg]
        def sign(elt,A=A):
            if not elt:return 0
            exp=[Q(str(v))for v in elt.to_list()]
            for _ in range(10000):
                x,y=A[:2]
                l=u=Q(0)
                for c in exp:
                    vv=[l*x,l*y,u*x,u*y]
                    l,u=min(vv)+c,max(vv)+c
                if l>0:return 1
                if u<0:return -1
                z=(x+y)/2
                q=value(co,z)
                assert q
                if (q>0)==A[2]: A[0]=z
                else: A[1]=z
            raise AssertionError("sign did not separate")
        ans.append((A,sign))
    return ans


def sv(p,x):
    out=p.ring.domain.zero
    for i in range(p.degree(),-1,-1):
        out=out*x+p.get((i,),p.ring.domain.zero)
    return out

def sturm(F):
    a=F.monic(); b=a.diff(0)
    seq=[a,b]
    x,y=a,b
    while y:
        r=-(x%y)
        if not r:break
        # normalize by squares, i.e. positive under every real embedding
        r=r/(r.LC**2)
        seq.append(r)
        x,y=y,r
    return seq

def variations(seq,x,sign):
    s=[]
    for p in seq:
        z=sign(sv(p,x))
        if z:s.append(z)
    return sum(a!=b for a,b in zip(s,s[1:]))

def diag():
    K,nr,a,pol,Q0,Q1=stage()

    ss=sturm(pol)
    def Z(r):return K.from_sympy(S.Rational(r))
    counts=[variations(ss,Z(-1),s)-variations(ss,Z(1),s) for br,s in embed(K,nr)]
    assert counts==[2,3,3,3,3]
    print("Real signed-last root counts in (-1,1):",counts)
    return K,nr,a,pol,Q0,Q1,ss
