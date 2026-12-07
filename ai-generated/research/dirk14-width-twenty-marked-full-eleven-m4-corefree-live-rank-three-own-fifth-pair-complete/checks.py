import sys
import sympy as S
mode = sys.argv[1] if len(sys.argv)>1 else "standard"
assert mode in ("standard","direct")
s,x,t,A,d=S.symbols("s x t A d")
m=lambda k:S.rf(2,k)/S.rf(2-s,k)
H=S.Matrix([[m(0),m(1)],[m(1),m(2)]])
assert S.factor(H.det()-2*s/((s-3)*(s-2)**2))==0
a,b=map(S.factor,H.inv()*S.Matrix([S.Rational(1,2),S.Rational(1,3)]))
assert S.factor(a-(s-2)*(2*s+3)/(6*s))==0
assert S.factor(b-(s-3)*(s-2)*(s+1)/(6*s))==0
assert S.factor(a*m(2)+b*m(3)-S.Rational(1,4)+s*(s+1)/(4*(s-4)*(s-3)))==0
assert a.subs(s,-1)==S.Rational(1,2) and b.subs(s,-1)==0
assert all(m(k).subs(s,-1)==S.Rational(2,k+2) for k in range(7))
print("mixed dead-peer affine reweighting forces s=-1 and a constant")
U=(70*x**4+(35*A-175)*x**3+(150-60*A)*x**2+(30*A-50)*x+5-4*A)/70
assert S.cancel(U.subs(x,1)-A/70)==0
def integral(f,var=x):
    if mode=="direct":
        return S.integrate(f,(var,0,1))
    return sum(c/(k+1) for (k,),c in S.Poly(f,var).terms())
assert all(S.cancel(integral(x**(k+1)*U))==0 for k in range(3))
N=S.cancel(integral(t*S.cancel((U.subs(x,t)-U)/(t-x)),t))
G=14*x**3-21*x**2+9*x-1
if mode=="standard":
    rem=lambda f:S.cancel(S.rem(f,U,x))
else:
    # Independent successive monomial remainder recurrence in the monic quotient.
    v=[S.Integer(1)]
    def rem(f):
        f=S.Poly(f,x)
        while len(v)<=f.degree():
            r=S.Poly(x*v[-1],x)
            v.append(S.expand(r.as_expr()-r.nth(4)*U))
        return S.cancel(sum(c*v[k] for (k,),c in f.terms()))
assert S.cancel(rem(N*(x-1)*G)+A/1400)==0
D=lambda y:429*y**6-1287*y**5+1485*y**4-825*y**3+225*y**2-27*y+1
Pd,r=S.div(D(d*x),x-1,x)
assert S.cancel(r-D(d))==0
cols=[rem(G*x**k) for k in range(3)]+[rem(Pd)]
mat=S.Matrix(4,4,lambda i,j:S.Poly(cols[j],x).nth(i))
Q=1001*d**5-2860*d**4+3080*d**3-1540*d**2+350*d-28
assert S.factor(mat.det()-243*A**2*d*Q/140)==0
assert S.gcd(S.Poly(D(d),d),S.Poly(Q,d)).degree()==0
if mode=="direct":
    fs=[S.Poly(D(d),d),S.Poly(Q,d)]
    r0,r1=fs[0].degree(),fs[1].degree()
    vals=[fs[0].all_coeffs()]*r1+[fs[1].all_coeffs()]*r0
    rows=[]
    for j,c in enumerate(vals):
        k=j if j<r1 else j-r1
        rows.append([0]*k+c+[0]*(r0+r1-k-len(c)))
    assert S.Matrix(rows).det()!=0
print("mixed-pair fixed terminal remainder determinant and nonzero-root obstruction verified")
