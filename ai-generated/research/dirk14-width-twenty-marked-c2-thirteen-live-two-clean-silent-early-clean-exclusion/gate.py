"""Exact Uvarov cubic and early-clean determinants."""
from itertools import permutations
import sys
import sympy as s
mode=sys.argv[1]
assert mode in ("fast","direct")
x,t,e,r=s.symbols("x t e r")
D=429*x**6-1287*x**5+1485*x**4-825*x**3+225*x**2-27*x+1
P,rem=s.div(D,x-r,x)
assert s.expand(rem-D.subs(x,r))==0
J=lambda f,v:s.Poly(f,v).integrate().as_expr()
K=60*t**2-60*t+12
assert K.subs(t,1)==12 and J(t**4*K,t).subs(t,1)==s.Rational(34,35)
assert all(J(t**(i+1)*K,t).subs(t,1)==1 for i in range(3))
W=5*(84*e-7)*t**3+5*(12-156*e)*t**2+5*(84*e-6)*t+4-60*e
H=J(t*(t-1)*W,t)
assert all(s.expand(J(t**(i+1)*W,t).subs(t,1)-e*W.subs(t,1))==0 for i in range(3))
def sylvester(a,b,v):
    A,B=s.Poly(a,v).all_coeffs(),s.Poly(b,v).all_coeffs()
    m,n=len(A)-1,len(B)-1
    rows=[[0]*i+A+[0]*(n-1-i) for i in range(n)]
    rows += [[0]*i+B+[0]*(m-1-i) for i in range(m)]
    return s.Matrix(rows).det(method="domain-ge")
def cv(f):
    return [s.Poly(f,t).nth(i) for i in range(3)]
R,B=map(cv,(s.prem(H,W,t),s.prem(D.subs(x,r*t),W,t)))
E=[]
for i,j in ((0,1),(0,2)):
    F=s.rem(s.expand(R[i]*B[j]-R[j]*B[i]),D.subs(x,r),r)
    E.append(s.Poly(F,e,r).exquo(s.Poly((12*e-1)**4,e,r)).as_expr())
assert [s.degree(f,e) for f in E]==[5,5]
res=(s.resultant(*E,e) if mode=="fast" else sylvester(*E,e))
res=s.rem(res,D.subs(x,r),r)
assert s.degree(res,r)==5
def m(z,p):
    return int(s.numer(z))*pow(int(s.denom(z)),-1,p)%p
def mp(f,v,p):
    return s.Poly.from_list([m(c,p) for c in s.Poly(f,v).all_coeffs()],v,modulus=p)
def det3(mat):
    if mode=="fast":
        return s.Matrix(mat).det()
    return sum((-1)**sum(v[i]>v[j] for i in range(3) for j in range(i+1,3))
               *s.prod(mat[i][v[i]] for i in range(3)) for v in permutations(range(3)))
for p,want in ((1237,27),(1361,808)):
    assert s.isprime(p) and 429%p
    DP=mp(D,x,p)
    roots=[a for a in range(p) if not DP.eval(a)]
    assert DP.degree()==6 and len(roots)==6 and 0 not in roots
    prod=1
    for a in roots:
        hp=mp(P.subs(r,a),x,p)
        prim=mp(J(x*P,x).subs(r,a),x,p)
        eta=int(prim.eval(a))*pow(a*a*int(hp.eval(a))%p,-1,p)%p
        assert eta
        w=mp(W.subs(e,eta),t,p)
        assert w.degree()==3
        H0=mp(H.subs(e,eta),t,p).rem(w)
        P0=mp(P.subs({r:a,x:a*t}),t,p).rem(w)
        P1=(mp(t,t,p)*P0).rem(w)
        prod=prod*int(det3([[int(q.nth(i)) for q in (H0,P0,P1)] for i in range(3)]))%p
        assert [mp(f.subs(r,a),e,p).degree() for f in E]==[5,5]
        assert m(res.subs(r,a),p)
    assert prod==want
print("Fixed three-donor affine-primitive and four-donor constant-primitive cases excluded.")
