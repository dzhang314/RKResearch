"""Exact resultant coprime places for the active three-group old reverse branch."""
import sys,json
from hashlib import sha256
import sympy as S
l,T=S.symbols("l T")
Q=S.Rational
def fact(x):return S.factor(S.cancel(x))

def math():
    g=lambda x:x**5-5*x**4/2+25*x**3/11-10*x*x/11+5*x/33-Q(1,132)
    h=lambda x:x**4-2*x**3+4*x*x/3-x/3+Q(1,42)
    nu=l**4*(5-3*l)/(5*l-3)
    mu=[fact((l**(i+1)-nu)/(i+1))for i in range(5)]
    z=fact(-2*l*(l+1)/((l-3)*(3*l-1)))
    a=fact(Q(44,7)*nu-132*(h(l)+Q(22,7)*g(l)))
    b=fact(132*l*g(l)-nu)
    assert S.factor(S.gcd(S.numer(a),S.numer(b)))==l*(l-1)
    e=fact(b/a)
    c=fact(l+e*h(l)/g(l))
    N=(T-c)*g(T)+e*h(T)
    np=S.Poly(N,T)
    assert np.degree()==6 and np.LC()==1
    f=fact(N.subs(T,z))
    factor=S.Poly(S.cancel(S.numer(f)/(l*l*(l-1)*(3*l-5))),l,domain=S.ZZ)
    assert factor.is_irreducible and factor.degree()==18
    hs=sha256(json.dumps(list(map(str,factor.all_coeffs())),separators=(",",":")).encode()).hexdigest()
    assert hs=="8f634a3483ff52ecaba4e53e3dc4bff6b2216996a692eb89a561ff3752132351"
    print("The only nonendpoint first-clock factors are 3l−5 and this degree18:",hs)
    r=Q(5,3)
    assert z.subs(l,r)==r and fact(N.subs({l:r,T:0}))==0
    assert all(S.denom(x).subs(l,r)!=0 and S.numer(x).subs(l,r)!=0 for x in [z,e,c,g(l)])
    C= [fact(mu[4]-z*mu[3]),fact(z*mu[2]-mu[3]),fact(mu[2]-z*mu[1])]
    zero=S.factor(z.subs(l,-1))
    assert zero==0
    return [S.Poly(3*l-5,l,domain=S.ZZ),factor,S.Poly(l+1,l,domain=S.ZZ)],(z,np.all_coeffs(),C)

def at(expr,l0,p):
    num,den=expr.as_numer_denom()
    a=int(S.Poly(num,l,domain=S.ZZ).eval(l0))%p
    b=int(S.Poly(den,l,domain=S.ZZ).eval(l0))%p
    if not b:raise ZeroDivisionError()
    return a*pow(b,-1,p)%p

def place(slot,P,data):
    z,N,C=data
    for p in list(S.primerange(101,650)):
        if int(P.LC())%p==0:continue
        qp=S.Poly(P.as_expr(),l,modulus=p)
        for r in range(p):
            if qp.eval(r):continue
            try:
                w=at(z,r,p)
                n=S.Poly.from_list([at(f,r,p)for f in N],T,modulus=p)
                a,b,c=(at(f,r,p)for f in C)
            except ZeroDivisionError:continue
            if n.degree()!=6:continue
            No=n*S.Poly(T*(T-1),T,modulus=p)
            if No.eval(w) or No.gcd(No.diff()).degree()!=0:continue
            if slot==2:
                assert w==0
                F=FF=n  # Additional old group 1 is forbidden by the old endpoint moments.
            else:
                if w in (0,1):continue
                F=n.exquo(S.Poly(T-w,T,modulus=p))
                FF=F*S.Poly(T*(T-1),T,modulus=p)
            # Any allowable pair has an interior first entry, excluding the endpoint pair 0,1.
            assert F.degree() in (5,6) and FF.degree() in (6,7)
            U=S.Poly(b+c*T,T,modulus=p)
            if not U or F.gcd(U).degree()!=0:continue
            V=S.Poly(-a-b*T,T,modulus=p)
            W=sum(x*V**k*U**(FF.degree()-k)for k,x in enumerate(reversed(FF.all_coeffs())))
            q=F.gcd(W)
            if q.degree()!=0:continue
            d=int(F.resultant(W))%p
            assert d
            print("Same-plane guarded coprime place (degree,p,l,z,resultant):",P.degree(),p,r,w,d)
            return P.degree(),p,r,w,d
    raise RuntimeError("No suitable small place")

def main():
    f,d=math()
    print("The linear factor l=5/3 forces the forbidden N(0)=0.")
    assert place(1,f[1],d)==(18,101,5,70,92)
    assert place(2,f[2],d)==(1,101,100,0,10)
if __name__=="__main__":main()
