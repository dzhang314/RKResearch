"""Exact origin-clean fourth zero-head elimination."""
import sys
import sympy as s
mode=sys.argv[1]
assert mode in ("fast","direct")
x,t,e,r=s.symbols('x t e r')
D=429*x**6-1287*x**5+1485*x**4-825*x**3+225*x**2-27*x+1
W=5*(84*e-7)*t**3+5*(12-156*e)*t**2+5*(84*e-6)*t+4-60*e
K=s.QQ.frac_field(e,r)
U=s.Poly(W,t,domain=K).monic()
T=s.Poly(t,t,domain=K)
def numerator(U,X,m):
    return m[0]*X**2+(m[1]+U.nth(2)*m[0])*X+m[2]+U.nth(2)*m[1]+U.nth(1)*m[0]
N=numerator(U,T,[s.Rational(1,j+2)-e for j in range(3)])
D0=s.Poly(D.subs(x,r*t),t,domain=K)
RR=(s.invert(T,U)*N*D0).rem(U)
num,den=s.fraction(s.factor(RR.nth(2)))
E=s.rem(num,D.subs(x,r),r)
assert s.expand(den-112*(15*e-1))==0
assert s.expand(E-(e*(-51480*r**5+142560*r**4-148500*r**3+72000*r**2-16200*r+1328)
           +3432*r**5-9504*r**4+9900*r**3-4800*r**2+1080*r-89))==0
def mp(f,v,p):
    return s.Poly.from_list([int(s.numer(z))*pow(int(s.denom(z)),-1,p)%p
                              for z in s.Poly(f,v).all_coeffs()],v,modulus=p)
def Syl(A,B,p):
    a,b=A.all_coeffs(),B.all_coeffs()
    m,n=len(a)-1,len(b)-1
    M=[[0]*i+a+[0]*(n-1-i) for i in range(n)]
    M += [[0]*i+b+[0]*(m-1-i) for i in range(m)]
    return int(s.Matrix(M).det())%p
J=lambda f:s.Poly(f,t).integrate().as_expr()
for p in (1237,1361):
    assert s.isprime(p) and 429%p
    dp=mp(D,x,p)
    roots=[a for a in range(p) if not dp.eval(a)]
    assert dp.degree()==6 and len(roots)==6 and 0 not in roots
    X=mp(t,t,p)
    for a in roots:
        e1=mp(E.subs(r,a),e,p)
        assert e1.degree()==1 and e1.nth(0)
        eta=-int(e1.nth(0))*pow(int(e1.nth(1))%p,-1,p)%p
        assert eta and (15*eta-1)%p and (12*eta-1)%p
        u=mp(W.subs(e,eta),t,p).monic()
        assert u.degree()==3 and u.eval(0) and u.eval(1)
        ns=[(pow(j+2,-1,p)-eta)%p for j in range(3)]
        n=numerator(u,X,[int(m) for m in ns])
        DD=mp(D.subs(x,a*t),t,p)
        R=(n*DD*s.invert(X,u)).rem(u)
        assert R.degree()<=1 and R
        F=[]
        for j in (0,1):
            H=mp(J((X**(j+1)*(X-1)*u).as_expr()),t,p)
            L=(n*H.exquo(X)).rem(u)
            assert L.degree()<=j+1
            F.append((R*H-DD*L).exquo((X-1)*u))
        assert [f.degree() for f in F]==[3,4]
        assert (s.gcd(*F).degree()==0) if mode=="fast" else Syl(*F,p)
print("The sole-clean-origin fourth zero head is impossible at every fixed root.")
