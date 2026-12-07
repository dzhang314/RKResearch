#!/usr/bin/env python3
import sys
import sympy as S

x,d,s=S.symbols("x d s")
direct=len(sys.argv)>1 and sys.argv[1]=="direct"

def integral(poly):
    if direct:
        return S.expand(S.integrate(poly,(x,0,1)))
    return S.expand(sum(coef/S.Integer(power[0]+1) for power,coef in S.Poly(poly,x).terms()))

D=429*x**6-1287*x**5+1485*x**4-825*x**3+225*x**2-27*x+1
Dd=D.subs(x,d*x)
q,rem=S.div(Dd,x-1,x)
assert S.expand(rem-D.subs(x,d))==0
F=56*integral(x*Dd)
G=S.cancel(140*integral(x*q)/d)
assert S.expand(F-(3003*d**6-10296*d**5+13860*d**4-9240*d**3+3150*d**2-504*d+28))==0
assert S.expand(G-(95667*d**5-261261*d**4+266805*d**3-125125*d**2+26250*d-1890))==0

def sylvester(f,g):
    fp=S.Poly(f,d);gp=S.Poly(g,d)
    m,n=fp.degree(),gp.degree()
    rows=[]
    for p,N in [(fp,n),(gp,m)]:
        coeff=p.all_coeffs()
        for i in range(N):
            rows.append([0]*i+coeff+[0]*(m+n-len(coeff)-i))
    return S.Matrix(rows).det(method="bareiss")

res=[]
for P,n in [(F,6),(G,5)]:
    assert S.Poly(P,d).degree()==n
    assert S.Poly(D.subs(x,d),d).degree()==6
    a=S.resultant(D.subs(x,d),P,d) if not direct else sylvester(D.subs(x,d),P)
    assert a!=0 and S.gcd(D.subs(x,d),P)==1
    res.append(a)
assert res==[-4109249619028125,-1313742018764023179150105]
print("Terminal moment degrees 6,5, both exact coprime; resultants",*res)

m=[S.prod(S.Integer(j+2)/(j+2-s) for j in range(k)) for k in range(4)]
M=S.Matrix([[m[0],m[1]],[m[1],m[2]]])
det=S.factor(M.det())
assert S.cancel(det-2*s/((s-3)*(s-2)**2))==0
if direct:
    a,b=M.inv()*S.Matrix([S.Rational(1,2),S.Rational(1,3)])
else:
    a,b=S.Rational(1,2)*m[2]/det-S.Rational(1,3)*m[1]/det,(S.Rational(1,3)-S.Rational(1,2)*m[1])/det
assert S.cancel(a-(s-2)*(2*s+3)/(6*s))==0
assert S.cancel(b-(s-3)*(s-2)*(s+1)/(6*s))==0
err=S.factor(a*m[2]+b*m[3]-S.Rational(1,4))
assert S.cancel(err+s*(s+1)/(4*(s-4)*(s-3)))==0
assert S.simplify(a.subs(s,-1))==S.Rational(1,2)
assert S.simplify(b.subs(s,-1))==0
print("Affine reweight determinant and residual exact; parameter -1 gives constant reweight.")
print("PASS: all same-clock-sixth terminal tests.")
