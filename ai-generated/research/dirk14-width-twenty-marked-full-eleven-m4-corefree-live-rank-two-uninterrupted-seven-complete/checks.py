import sys
import sympy as S
mode=sys.argv[1] if len(sys.argv)>1 else "standard"
assert mode in ("standard","direct")
x,d=S.symbols("x d")
D=429*x**6-1287*x**5+1485*x**4-825*x**3+225*x**2-27*x+1
assert S.expand(D-S.diff(S.legendre(7,2*x-1),x)/56)==0
E=S.cancel((S.legendre(6,2*x-1)+S.legendre(7,2*x-1))/x)
assert S.expand(E-(3432*x**6-11088*x**5+13860*x**4-8400*x**3+2520*x**2-336*x+14))==0
coeff=lambda f,k:S.Poly(f,x).nth(k)*d**k
def K(f):
    if mode=="standard":
        return coeff(f,6)*x**2+(coeff(f,5)+5*coeff(f,6))*x+coeff(f,4)+5*coeff(f,5)+15*coeff(f,6)
    return sum(coeff(f,k)*a*x**(k-4-i) for k in range(7) for i,a in enumerate([1,5,15,35]) if k-4-i>=0)
KD,KE=map(S.factor,[K(D),K(E)])
assert S.expand(KD-33*d**4*(13*d**2*x**2+65*d**2*x+195*d**2-39*d*x-195*d+45))==0
assert S.expand(KE-132*d**4*(26*d**2*x**2+130*d**2*x+390*d**2-84*d*x-420*d+105))==0
C=1001*d**3-1287*d**2+495*d-55
assert S.expand(sum(a*coeff(D,k) for a,k in zip([1,5,15,35],range(3,7)))-15*d**3*C)==0
Q=156*d**2-130*d+23
assert S.factor(S.resultant(KD,KE,x)-11100220560*d**20*Q)==0
assert S.gcd(S.Poly(C,d),S.Poly(Q,d)).degree()==0
if mode=="direct":
    f,g=S.Poly(C,d),S.Poly(Q,d)
    rows=[]
    for i in range(g.degree()):
        cs=f.all_coeffs()
        rows.append([0]*i+cs+[0]*(f.degree()+g.degree()-i-len(cs)))
    for i in range(f.degree()):
        cs=g.all_coeffs()
        rows.append([0]*i+cs+[0]*(f.degree()+g.degree()-i-len(cs)))
    assert S.Matrix(rows).det()!=0
# Taylor line elimination, inherited small determinant checked again.
T=S.series(E/D,x,0,5).removeO()
assert [S.expand(T).coeff(x,i) for i in (2,3,4)]==[504,7308,111636]
assert 504*111636-7308**2==2857680
print("fixed D,E quotients, sixth pivot cubic and coprime scalar-line resultant verified")
