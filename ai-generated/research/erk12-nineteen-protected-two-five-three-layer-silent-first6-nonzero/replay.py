#!/usr/bin/env python3
"""Exact all-nonzero corrected-silent clean6 repeat dispatch."""
import sympy as s
X,a,b,c=s.symbols('X a b c')
F=s.factor;R=s.Rational
h=lambda x:10*x*x-12*x+3
L=-a*a/(2*h(a))
D=lambda x:L*h(x)
m1=lambda x:D(x)+s.sympify(x)**2/2
rhob=(a*m1(b)-b**3/3)/D(b)
rho=2*X/3+(rhob-2*b/3)*(X-a)/(b-a)
ell=-a*m1(b)/(2*(b-a)*D(b))
m2=lambda x:s.sympify(x)**3/3+rho.subs(X,x)*D(x)
u=(b*m1(X)-m2(X))/(a*(b-a))
v=(m2(X)-a*m1(X))/(b*(b-a))
G=F(u*D(a)+v*D(b)-ell*(X-a)*D(X))
G4=F(s.fraction(G)[0]/(a*(X-a)*(X-b)))
G41=s.Poly(G4,X).nth(1)
G40=s.Poly(G4,X).nth(0)
assert F(G-a*(X-a)*(X-b)*G4/(4*b*h(a)**2*h(b)))==0
c0=-G40/G41
def analyser(acon,bcon,ccon,kind):
    def fresh(f):
        return F(f.subs({a:acon,b:bcon},simultaneous=True))
    DH=lambda x:fresh(D(X)).subs(X,x)
    L0=fresh(L)
    rh=fresh(rho);el=fresh(ell);uu=fresh(u);vv=fresh(v)
    ac,bc,cc=acon,bcon,ccon
    A1=lambda x:F(DH(x)+x*x/2)
    Ac2=lambda x:F(x**3/3+rh.subs(X,x)*DH(x))
    A3fit=F(s.interpolate([(ac,ac*ac/2),(bc,F((ac*ac*A1(bc)-bc**4/4)/DH(bc))),
       (cc,F((uu.subs(X,cc)*ac**3+vv.subs(X,cc)*bc**3-cc**4/4)/DH(cc)))],X))
    ACTfit=F(s.interpolate([(ac,0),(bc,F(A1(bc)*DH(ac)/DH(bc))),
       (cc,F((uu.subs(X,cc)*ac*DH(ac)+vv.subs(X,cc)*bc*DH(bc))/DH(cc)))],X))
    m0=X; m_1=A1(X); m_2=Ac2(X); m_3=F(X**4/4+A3fit*DH(X))
    S0=ac+bc+cc;P0=ac*bc+ac*cc+bc*cc
    A0=m0-(m_3-S0*m_2+P0*m_1)/(ac*bc*cc)
    gAd=F(L0*(10*m_2-12*m_1+3*m0)-DH(0)*A0-el*(X-ac)*DH(X))
    gACd=F(L0*(10*m_3-12*m_2+3*m_1)-ACTfit*DH(X))
    pi=(X-ac)*(X-bc)*(X-cc)
    Qad=F(gAd/pi);Qac=F(gACd/pi)
    return Qad,Qac


G0=G41/2
M4=G4
assert F(G0.subs(b,R(3,10)/a)-9*h(a)**2/(20*a*a))==0
L1=14*a*b-6*a-6*b+3
L2=40*a*b-15*a-15*b+6
assert F(M4.subs(X,1)-L1*L2)==0

def digits(z):
    P=145*z*z-102*z+18
    H=335*z*z-246*z+45
    f=(90*z*z-57*z+9)/(2*P)
    assert F(h(f)-3*h(z)*H/(2*P**2))==0
    assert s.discriminant(P,z)==-36 and f.subs(z,R(9,25))==1
    KA=5800*z**4-18000*z**3+14862*z*z-4788*z+540
    KB=200*z**4+4365*z**3-4881*z*z+1782*z-216
    A=KA*X+KB
    C=(80*z-30)*X-55*z+21
    assert F(KA*C.subs(X,0)-s.diff(C,X)*KB
             +4*(25*z-9)*h(z)*H)==0
    return P,H,f,A,C

P,H,c4,A,C=digits(b)
assert F(c0.subs(a,1)-c4)==0
q1,q2=analyser(s.S.One,b,c4,'a')
assert F(q1+P*A/(4*b*(3*b-1)*(10*b-3)*h(b)*H))==0
assert F(q2-3*P*C/(4*h(b)*H))==0
P,H,c4,A,C=digits(a)
assert F(c0.subs(b,1)-c4)==0
q1,q2=analyser(a,s.S.One,c4,'b')
assert F(q1+a*P*A/(4*(3*a-1)*(10*a-3)*h(a)**2*H))==0
assert F(q2-3*a*a*P*C/(4*h(a)**2*H))==0

b1=(6*a-3)/(14*a-6)
b2=(15*a-6)/(40*a-15)
for k,bb in enumerate([b1,b2]):
    q1,q2=analyser(a,bb,s.S.One,'c')
    q=3*a*a*(7*a-3)/(4*h(a)**2) if k==0 else -15*a*a*(X-1)*(8*a-3)/(4*h(a)**2)
    assert F(q2-q)==0

f=lambda z:z*z*(5*z-3)/(2*h(z))
P=70*a*b*c-30*(a*b+a*c+b*c)+15*(a+b+c)-9
ct=(f(a)-f(b))/(a-b)-(f(b)-f(c))/(b-c)
assert F(ct-3*(a-c)*P/(2*h(a)*h(b)*h(c)))==0
assert F(2*G0*P-s.diff(P,c)*M4.subs(X,c)+3*h(a)*h(b)*L2)==0
print("clean6 all nonzero: all four literal repeat placements excluded")
