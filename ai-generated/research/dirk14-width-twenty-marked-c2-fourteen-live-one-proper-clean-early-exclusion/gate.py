"""Exact fixed-root finite-place obstruction for the proper one-clean early chronology."""
import sys
import sympy as s
mode=sys.argv[1]
assert mode in ("fast","direct")
x,t,e,r=s.symbols("x t e r")
D=429*x**6-1287*x**5+1485*x**4-825*x**3+225*x**2-27*x+1
P,rem=s.div(D,x-r,x)
assert s.expand(rem-D.subs(x,r))==0
W=5*(84*e-7)*t**3+5*(12-156*e)*t**2+5*(84*e-6)*t+4-60*e
J=lambda f,v:s.Poly(f,v).integrate().as_expr()
def fmod(z,p):
    return int(s.numer(z))*pow(int(s.denom(z)),-1,p)%p
def mp(f,v,p):
    return s.Poly.from_list([fmod(z,p) for z in s.Poly(f,v).all_coeffs()],v,modulus=p)
def finite_det(A,B,p):
    ca=[int(a)%p for a in A.all_coeffs()]
    cb=[int(b)%p for b in B.all_coeffs()]
    m,n=len(ca)-1,len(cb)-1
    M=[[0]*i+ca+[0]*(n-1-i) for i in range(n)]
    M += [[0]*i+cb+[0]*(m-1-i) for i in range(m)]
    for j in range(m+n):
        k=next((k for k in range(j,m+n) if M[k][j]),None)
        if k is None:
            return False
        M[j],M[k]=M[k],M[j]
        v=pow(M[j][j],-1,p)
        for k in range(j+1,m+n):
            c=M[k][j]*v%p
            M[k]=[(x-c*y)%p for x,y in zip(M[k],M[j])]
    return True
xp=J(x*P,x)
for p in (1237,1361):
    assert s.isprime(p) and 429%p
    dp=mp(D,x,p)
    roots=[a for a in range(p) if not dp.eval(a)]
    assert dp.degree()==6 and len(roots)==6 and 0 not in roots
    X=mp(t,t,p)
    for a in roots:
        pp,ip=[mp(f.subs(r,a),x,p) for f in (P,xp)]
        eta=int(ip.eval(a))*pow(a*a*int(pp.eval(a))%p,-1,p)%p
        assert eta
        U=mp(W.subs(e,eta),t,p).monic()
        assert U.degree()==3 and U.eval(1) and U.eval(0)
        mu=[(pow(j+2,-1,p)-eta)%p for j in range(3)]
        N=mu[0]*X**2+(mu[1]+int(U.nth(2))*mu[0])*X+mu[2]+int(U.nth(2))*mu[1]+int(U.nth(1))*mu[0]
        P0=mp(P.subs({r:a,x:a*t}),t,p)
        R=(N*P0).rem(U)
        assert R.degree()<=1
        pol=[]
        for j in (0,1):
            H=mp(J((X**(j+1)*(X-1)*U).as_expr(),t),t,p).exquo(X)
            L=(N*H).rem(U)
            assert L.degree()<=j+1
            pol.append((R*H-P0*L).exquo(U))
        assert [f.degree() for f in pol]==[3,4]
        assert (s.gcd(*pol).degree()==0) if mode=="fast" else finite_det(*pol,p)

# The matched-r pass-cut fourth branch, with arbitrary total scalar eta.
K=s.QQ.frac_field(e)
U=s.Poly(W,t,domain=K).monic()
hs=[s.Poly(J(t**(j+1)*(t-1)*W,t),t,domain=K)
      .exquo(s.Poly(t*t*(t-1)**2,t,domain=K)) for j in (0,1)]
X=s.Poly(t,t,domain=K)
mat=s.Matrix([[v.nth(i) for v in (hs[1].rem(U),hs[0].rem(U),(X*hs[0]).rem(U))]
                for i in range(3)])
assert s.cancel(mat.det()+(15*e-1)*(20*e-1)/21)==0
assert W.subs({e:s.Rational(1,15),t:0})==0
W0=W.subs(e,s.Rational(1,20))
H0=J(t*(t-1)*W0,t)
for p,want in ((1237,476),(1361,284)):
    roots=[a for a in range(p) if not mp(D,x,p).eval(a)]
    U=mp(W0,t,p).monic()
    assert U.degree()==3
    X=mp(t,t,p)
    h=mp(H0,t,p).rem(U)
    prod=1
    for a in roots:
        D0=(X*mp(D.subs(x,a*t),t,p)).rem(U)
        h1=(X*h).rem(U)
        z=int(s.Matrix([[int(v.nth(i)) for v in (D0,h,h1)] for i in range(3)]).det())%p
        prod=prod*z%p
    assert prod==want

# The explicit fourth with the two scalar rational-head moments.
from math import factorial
d,q=s.symbols("d q")
W4=(7-q)*(6-q)*(5-q)*t**3-12*(6-q)*(5-q)*t**2+36*(5-q)*t-24
assert s.expand(W4.subs(q,4)-6*(t-2)*(t*t-2*t+2))==0
V4=s.expand((t-d)*d**3*W4.subs(t,t/d))
DP=s.Poly(P,x)
E=[]
for k in (0,1):
    f=sum(DP.nth(j)*r**j*factorial(j+k+1)*d**j*
          s.prod(m-q for m in range(j+k+2,k+7)) for j in range(6))
    E.append(s.Poly(s.rem(f,D.subs(x,r),r),d,q,r).primitive()[1].as_expr())
E.append(s.Poly(J(t*(t-1)*V4,t).subs(t,1),d,q,r).primitive()[1].as_expr())
assert [s.Poly(v,d,q,r).degree_list() for v in E]==[(5,5,5),(5,5,5),(4,3,0)]
def exact_sylvester(A,B,z):
    a,b=s.Poly(A,z).all_coeffs(),s.Poly(B,z).all_coeffs()
    m,n=len(a)-1,len(b)-1
    M=[[0]*i+a+[0]*(n-1-i) for i in range(n)]
    M += [[0]*i+b+[0]*(m-1-i) for i in range(m)]
    return s.Matrix(M).det(method="domain-ge")
RR=[]
for j,degree,fac in (
    (1,25,q**5*(q-3)*(q-4)**2*(q-5)**3*(q-6)**4),
    (2,20,(q-5)**3*(q-6)**2),
):
    res=(s.resultant(E[0],E[j],d) if mode=="fast"
         else exact_sylvester(E[0],E[j],d))
    res=s.rem(res,D.subs(x,r),r)
    assert s.degree(res,q)==degree
    RR.append(s.Poly(res,q,r).exquo(s.Poly(fac,q,r)).as_expr())
assert [s.degree(v,q) for v in RR]==[10,15]
for p in (1237,1361):
    for a in range(p):
        if mp(D,x,p).eval(a):
            continue
        fs=[mp(v.subs(r,a),q,p) for v in RR]
        assert [f.degree() for f in fs]==[10,15]
        assert (s.gcd(*fs).degree()==0) if mode=="fast" else finite_det(*fs,p)
print("All three- and four-proper-donor singleton one-clean placements excluded by exact replay.")
