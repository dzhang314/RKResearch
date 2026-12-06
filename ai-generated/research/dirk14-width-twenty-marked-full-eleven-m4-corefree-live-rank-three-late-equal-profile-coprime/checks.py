"""Exact finite remainder and donor moment dispatch for the coprime late-cut chart."""
import sys
from itertools import combinations
import sympy as s
mode=sys.argv[1] if len(sys.argv)>1 else "standard"
assert mode in ("standard","direct")
x,A,B,u,z,s0=s.symbols("x A B inv z s")
D=s.expand(s.diff(s.legendre(7,2*x-1),x)/56)
assert D==429*x**6-1287*x**5+1485*x**4-825*x**3+225*x**2-27*x+1
def shape(a,b):
    p={5:s.Integer(1)}
    for k in range(4,0,-1):
        p[k]=s.cancel(b*k*(k+1)*p[k+1]/((5-k)*(a*(k+2)-1)))
    F=sum(p[k]*x**(k-1) for k in range(1,6))
    G=sum(p[k]*x**k/s.Integer(k+1) for k in range(1,6))
    return F,G
def c_rem(f,F):
    if mode=="standard":
        return s.Poly(s.rem(f,F,x),x)
    # Independent monic top-coefficient reduction.
    p=s.Poly(f,x); ucoef=[s.Poly(F,x).nth(k) for k in range(4)]
    c=[p.nth(k) for k in range(p.degree()+1)]
    while len(c)>4:
        top=c.pop()
        i=len(c)-4
        for j in range(4):
            c[i+j]=s.cancel(c[i+j]-top*ucoef[j])
    return s.Poly(sum(a*x**j for j,a in enumerate(c)),x)
def cols(a,b):
    F,G=shape(a,b)
    c=[c_rem(f,F) for f in (G,x*G,D)]
    return F,G,s.Matrix([[p.nth(j) for p in c] for j in range(4)])
def dets(M):
    return [s.cancel(M[list(js),:].det()) for js in combinations(range(4),3)]
def numerator(f):
    return s.fraction(s.cancel(f))[0]
F,G,M=cols(A,B)
guard=B*(A-1)*(2*A-1)*s.prod(k*A-1 for k in (3,4,5,6))
eq=[]
for det in dets(M):
    n,d=s.fraction(det)
    # Every denominator factor must be accounted for by the actual guard.
    for f,_ in s.factor_list(d)[1]:
        assert s.rem(guard,f,A,B)==0,(f,d)
    factors=s.factor_list(n)[1]
    keep=[]
    for f,power in factors:
        if s.rem(guard,f,A,B)!=0:
            keep.append(f**power)
    eq.append(s.Poly(s.prod(keep),A,B).primitive()[1].as_expr())
gb=s.groebner(eq+[u*guard-1],u,B,A,domain=s.QQ)
assert gb.reduce(s.prod(j*A+1 for j in range(4,9)))[1]==0
# Actual exceptional A=1/2; B remains guarded.
F,G,M=cols(s.Rational(1,2),B)
gcd=s.Poly(s.gcd_list([numerator(v) for v in dets(M)]),B).monic().as_expr()
assert gcd==B**10
# b=0 separate sparse quartic, before any division by B.
p1=s.symbols("p1")
assert c_rem(D,x**4+p1).nth(3)==-825
mu,nu=s.symbols("mu nu")
mus=[-1170,-1287,-1386,s.Rational(-10296,7),s.Rational(-12441,10)]
nus=[585,891,1188,s.Rational(9438,7),s.Rational(11583,10)]
sigmas=[s.Rational(1,2),s.Rational(9,13),s.Rational(6,7),s.Rational(11,12),s.Rational(27,29)]
Ktable=[
 [-(z-1)/132300,s.Rational(1,264600)],
 [-(z-1)/274428,s.Rational(1,457380)],
 [-(z-1)/548856,s.Rational(1,823284)],
 [-7*(z-1)/7361640,s.Rational(1,1472328)],
 [-2*(z-1)/3864861,s.Rational(1,2576574)]
]
for j in range(4,9):
    F,G,M=cols(-s.Rational(1,j),B)
    g=s.Poly(s.gcd_list([numerator(v) for v in dets(M)]),B).monic().as_expr()
    assert s.expand(g-B**6*(B-s.Rational(1,j))**(j-3))==0
    F,G,M=cols(-s.Rational(1,j),s.Rational(1,j))
    pivot=M[:2,:2]
    assert pivot.det()!=0
    if mode=="standard":
        v=-pivot.inv()*M[:2,2]
    else:
        # Independent Cramer formula, column order is (nu,mu).
        rhs=-M[:2,2]
        v=s.Matrix([rhs.row_join(pivot[:,1]).det()/pivot.det(),
                    pivot[:,0].row_join(rhs).det()/pivot.det()])
    assert tuple(v)==(nus[j-4],mus[j-4])
    assert M*s.Matrix([v[0],v[1],1])==s.zeros(4,1)
    assert v[1]!=0 and -v[0]/v[1]==sigmas[j-4]
    assert F.subs(x,1)!=0
    assert s.degree(s.gcd(F,G),x)==0
    us=list(reversed(s.Poly(F,x).all_coeffs()))
    # Dead-fifth polynomial and repeated-root ODE.
    Fdead=sum(us[n]*x**n/s.Integer(n+2) for n in range(5))
    assert s.expand(x*(1-x)*s.diff(Fdead,x,2)+(3-j*x)*s.diff(Fdead,x)
                    +4*(j+3)*Fdead)==0
    # Live hypergeometric polynomial and two actual moment shifts.
    mom=lambda n:s.rf(2,n)/s.rf(2-s0,n)
    Fhyp=sum(us[n]*s.rf(2,n)*x**n/s.rf(3-s0,n) for n in range(5))
    assert s.cancel(x*(1-x)*s.diff(Fhyp,x,2)+(3-s0-j*x)*s.diff(Fhyp,x)
                    +4*(j+3)*Fhyp)==0
    Mk=[sum(us[n]*mom(n+k)*x**n for n in range(5)) for k in range(3)]
    assert s.cancel((2-s0)*Mk[0]-x*s.diff(Fhyp,x)-(2-s0)*Fhyp)==0
    assert s.cancel((2-s0)*Mk[1]-x*s.diff(Fhyp,x)-2*Fhyp)==0
    gg=s.Poly(s.gcd_list([numerator(v.subs(x,1)) for v in Mk]),s0).monic().as_expr()
    assert s.expand(gg-(s0+j-1)*(s0+j-2))==0
    for k,S in enumerate((-j+1,-j+2)):
        def Mfun(p):
            return s.cancel(sum(c*s.rf(2,powx[0])/s.rf(2-S,powx[0])
                            for powx,c in s.Poly(p,x).terms()))
        assert all(Mfun(f)==0 for f in (F,x*F,x*x*F,G,x*G))
        def N(f):
            if mode=="standard":
                q,r0=s.div(f-f.subs(x,z),x-z,x)
                assert r0==0
            else:
                q=sum(c*sum(x**(n[0]-1-i)*z**i for i in range(n[0]))
                      for n,c in s.Poly(f,x).terms())
            return Mfun(q)
        K=s.cancel(F.subs(x,z)*N(G)-G.subs(x,z)*N(F))
        assert s.cancel(K-Ktable[j-4][k])==0
print("Verified guarded finite quartic mesh, exact donor moment endpoints and all ten sixth divided-difference obstructions.")
