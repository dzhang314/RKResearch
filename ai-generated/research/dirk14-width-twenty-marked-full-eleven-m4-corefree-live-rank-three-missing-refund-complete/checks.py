import sys
import sympy as S
mode=sys.argv[1] if len(sys.argv)>1 else "standard"
assert mode in ("standard","direct")
x,t,d=S.symbols("x t d")
U3=(14*x**3-21*x**2+9*x-1)/14
U4=(x-1)*U3
def integral(f,var=x):
    if mode=="direct":
        return S.integrate(f,(var,0,1))
    return sum(c/(k+1) for (k,),c in S.Poly(f,var).terms())
assert all(S.cancel(integral(x**(k+1)*U4))==0 for k in range(3))
assert S.cancel(U4.subs(x,1))==0
N=S.cancel(integral(t*S.cancel((U4.subs(x,t)-U4)/(t-x)),t))
assert S.cancel(N-(420*x**3-770*x**2+410*x-57)/840)==0
D=lambda y:429*y**6-1287*y**5+1485*y**4-825*y**3+225*y**2-27*y+1
Pd,r=S.div(D(d*x),x-1,x)
assert r==D(d)
if mode=="standard":
    rem=S.rem(N*Pd,U3,x)
else:
    v=[S.Integer(1)]
    pol=S.Poly(N*Pd,x)
    while len(v)<=pol.degree():
        r=S.Poly(x*v[-1],x)
        v.append(S.expand(r.as_expr()-r.nth(3)*U3))
    rem=S.expand(sum(c*v[k] for (k,),c in pol.terms()))
Q=1001*d**5-2860*d**4+3080*d**3-1540*d**2+350*d-28
assert S.factor(S.Poly(rem,x).nth(2)+9*d*Q/56)==0
assert S.gcd(S.Poly(Q,d),S.Poly(D(d),d)).degree()==0
if mode=="direct":
    f=S.Poly(D(d),d);g=S.Poly(Q,d)
    rows=[]
    for i in range(g.degree()):
        cs=f.all_coeffs()
        rows.append([0]*i+cs+[0]*(f.degree()+g.degree()-i-len(cs)))
    for i in range(f.degree()):
        cs=g.all_coeffs()
        rows.append([0]*i+cs+[0]*(f.degree()+g.degree()-i-len(cs)))
    assert S.Matrix(rows).det()!=0
print("Radau cubic and quadrature numerator, fixed terminal quadratic remainder, nonzero-root guard verified")
