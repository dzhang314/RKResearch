#!/usr/bin/env python3
"""Exact old3-zero first-clean6 exit without a silence premise."""
import sympy as s
X,a,c,u=s.symbols('X a c u')
R=s.Rational;f=s.factor
def gates(D,aa,cc):
    d=lambda x:f(D.subs(X,x))
    m1=lambda x:f(d(x)+s.sympify(x)**2/2)
    rho=aa-X/3
    B=f(s.interpolate([(0,aa**2),(aa,aa**2/2),
         (cc,f((aa*aa*m1(cc)-cc**4/4)/d(cc)))],X))
    T=f(s.interpolate([(0,-aa**2/2),(aa,0),
         (cc,f(-aa**2*m1(cc)/(2*d(cc))))],X))
    m2=X**3/3+rho*D
    m3=X**4/4+B*D
    U=(cc*m1(X)-m2)/(aa*(cc-aa))
    V=(m2-aa*m1(X))/(cc*(cc-aa))
    S=f(m3-(aa+cc)*m2+aa*cc*m1(X))
    M=f(U*aa*d(aa)+V*cc*d(cc)-T*D)
    return S,M
U0=u*X*X-3*(u+1)*X/2+(u+2)/2
V0=4*X*X+(-3-9*a/2)*X+3*a
W0=(10*X*X-12*X+3)/4+u*(X-R(1,2))*(X-1)

qa=(u+2)/(2*(u-1))
cases=[
 (U0,R(1),qa,(u-1)**2*(u+2)*(2*u-5)),
 (V0,a,R(1),3*(3*a-2)*(5*a-2)),
 (W0,R(1,2),R(1),-2*u-3),
]
for D,aa,cc,target in cases:
    S,M=gates(D,aa,cc)
    assert f(S.subs(X,0))==f(M.subs(X,0))==0
    z=s.fraction(f(S/(X*(X-aa)*(X-cc))))[0]
    w=s.fraction(f(M/(X*(X-aa)*(X-cc))))[0]
    assert f(s.resultant(z,w,X)-target)==0
S0,M0=gates(V0,a,R(1))
assert f((S0/(X*(X-a)*(X-1))).subs(a,R(2,5))+R(5,4)*(X-1))==0

# Raw5 is the compulsory repeat at the normalized first clean clock 1.
D0=f((c-a/2)*X-a*c+u*(X-a)*(X-c))
St,Mk=gates(D0,a,c)
S=f(St.subs(X,1));T=f(Mk.subs(X,1))
prim=3*u-4*u*(a+c)+6*u*a*c+4*c-2*a-6*a*c
assert f(12*s.integrate(X*D0,(X,0,1))-prim)==0
S0=s.fraction(S)[0];T0=s.fraction(T)[0]
PS=26*a*a*c-16*a*a-16*a*c*c-2*a*c+9*a+8*c*c-6*c
PT=(2*a-c)*(4*a*c+a-2*c)
assert f(s.resultant(prim,S0,u)-3*(a-1)*(c-1)*PS)==0
assert f(s.resultant(prim,T0,u)+3*(a-1)*(c-1)*PT)==0
assert f(PS.subs(c,2*a)+3*a*(2*a-1)**2)==0
assert f(PS.subs(c,a/(2-4*a))+3*a*(3*a-1)*(5*a-2)/(2*a-1))==0
assert all(a.subs(a,k)/(2-4*k)==l for k,l in [(R(1,3),R(1,2)),(R(2,5),R(1))])
assert (c*(c-3*a/2)).subs({a:R(1,3),c:R(1,2)})==0
print("old3 zero and first clean6: all three actual repeat placements excluded without silence")
