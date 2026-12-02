"""Original-profile mate resultants at both old labels; no fitted coefficients."""
from sympy import QQ, Rational, factor, resultant, symbols
from sympy.polys.fields import field

F,s,t,d=field('s t d',QQ); O=F(1)
B0=(d/s+O/2)/(s-1); A0=-O/2-B0
alpha=s*s/2+d
E=lambda z:2*d/3+(alpha-s**3/3-2*d/3)*(z-1)/(s-1)
f=lambda z:-alpha*(z-1)/(2*(s-1))
q=(f(t)-A0*d-B0*E(t))/(A0*t*t/2+B0*t**3/3)
C=(d/q-A0*t-B0*t*t)/(t*(t-1)*(t-s))
A=A0+C*s; B=B0-C*(s+1)
beta=B/C+1+s+t
G=lambda z:-A*z*z/(2*C)-B*z**3/(3*C)-z**4/4
J=lambda z:(C*s*t-beta*A)*z*z/2+(A-C*(s+t+s*t)-beta*B)*z**3/3
ss,tt,dd=[v.as_expr() for v in (s,t,d)]
guard=dd*ss*(ss-1)*(2*dd+ss)*(2*dd+ss*ss)
for z, ans, cases in [
 (O,-3*dd*(2*dd+ss**2)**2*(ss-1)*(2*dd+2*ss**2-ss)*(2*dd+3*ss**2-2*ss),
  [(ss*(1-2*ss)/2, (4*ss-1)*(tt-1)/12,-(2*ss-1)*(tt-1)/6),
   (ss*(2-3*ss)/2,-(2*ss-1)/12,(3*ss-2)/12)]),
 (s,-3*dd*ss**5*(2*dd+ss**2)**2*(ss-1)*
    (-4*dd*ss+6*dd+ss**2)*(-2*dd*ss+4*dd+ss**2),
  [(ss**2/(4*ss-6),ss**3*(ss-2)/12,ss**3/12),
   (ss**2/(2*ss-4),ss**2*(ss-4)*(ss-tt)/12,ss**2*(ss-tt)/6)])
]:
    g,j=G(z),J(z)
    assert factor(resultant(g.numer.as_expr(),j.numer.as_expr(),tt)-ans)==0
    for v in (g,j):
        for p,e in __import__('sympy').factor_list(v.denom.as_expr())[1]:
            assert e<=3
            # Each original test denominator factor divides the live guard.
            from sympy import Poly
            assert Poly(guard,ss,tt,dd,domain=QQ).rem(Poly(p,ss,tt,dd,domain=QQ))==0
    for d0,g0,j0 in cases:
        assert factor(g.as_expr().subs(dd,d0)-g0)==0
        assert factor(j.as_expr().subs(dd,d0)-j0)==0
print('Both literal old mates: original quartic-cofactor-numerator resultants and all four guarded specialization pairs')

U=lambda z:-s*z*z/2+(1+s)*z**3/3-z**4/4
c=(d+O/2)/(s-1); e=-O/2-c
J0=lambda z:e*z*z/2+c*z**3/3
assert U(O)==-(2*s-1)/12 and U(s)==s**3*(s-2)/12
for v,y0,y1 in [(-ss/2,-Rational(1,6),-ss**3/6),
                (-ss**2/2,(ss-2)/12,-ss**3*(2*ss-1)/12)]:
    assert factor(J0(O).as_expr().subs(dd,v)-y0)==0
    assert factor(J0(s).as_expr().subs(dd,v)-y1)==0
    assert y0.subs(ss,Rational(1,2))!=0 and y1.subs(ss,2)!=0
print('Real-origin-first sisters: neither old mate is a simultaneous actual quartic zero')

S,T,u,h=symbols('S T u h')
C0=-4*(2*S**2-S-3*T)*h+T**2*u*(2*S-3)*(2*S*T-3*S-T)
C1=-4*(4*S**2-3*S*T-5*S+3*T)*h+T**2*u*(2*S-3)*(4*S*T-6*S-3*T**2+4*T)
assert factor(C0.subs(T,1)+(2*S-3)*(S+1)*(4*h+u))==0
assert factor(C1.subs(T,1)+(2*S-3)*(2*S-1)*(4*h+u))==0
assert resultant(S+1,2*S-1,S)==-3
from sympy import Matrix
B=Matrix([[1,S],[1,S**2]])
vs=B.inv()*Matrix([T*T/2+2*h/u,T**3/3+4*h/(3*u)])
assert [factor(x.subs({T:1,h:-u/4})) for x in vs]==[0,0]
assert factor(resultant(C0,C1,h)+36*T*T*u*(S-T)**2*(2*S-3)*(T-1))==0
print('Actual honest-old cubic-line mate equals the older receiver; subsequent nonmatching resultant retains all live factors')
