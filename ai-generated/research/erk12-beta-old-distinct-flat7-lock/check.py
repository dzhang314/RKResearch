"""Exact polynomial identities for the one-dead, two-dead and minimal B4 gates."""
import sympy as S
X,x,y,z,t,r=S.symbols('X x y z t r');Q=S.Rational
I=lambda p:sum(v/Q(j[0]+1)for j,v in S.Poly(p,X).terms())
W=lambda p:I(X*(1-X)*p)

def one_dead():
    R70=Q(1,120)-(x+y)/60+x*y/24
    R71=-Q(1,90)+x/40+t/60-x*t/24
    R72=Q(1,360)-x/120
    P4=(X-x)*(X-y)*(X-z)*(X-t)
    lr=R70*R71+R72*W((X-x)*(X-y)*(X-t))
    assert S.factor(lr-(1-t)*(2*y-(1+10*y)*x+15*y*x*x)/43200)==0
    T=x/(15*x*x-10*x+2);ep=x*y*(Q(1,40)-t/24)-(y-x/2)*(Q(1,90)-t/60)
    assert S.factor(ep.subs(y,T)+x*x*(45*t*x-15*t-30*x+11)/(360*(15*x*x-10*x+2)))==0
    assert 45*t*Q(1,3)-15*t-30*Q(1,3)+11==1
    td=(30*x-11)/(15*(3*x-1))
    Tx=W((X-y)*(X-z)*(X-t));Ty=W((X-x)*(X-z)*(X-t))
    V=x*x*Tx-y*(3*x-2*y)*Ty
    D=75*x*z-45*x-30*z+20;N=45*x*z-30*x-20*z+14
    assert S.factor(V.subs(y,T)-x**3*(15*x*x-10*x+1)*(t*D-N)/(60*(15*x*x-10*x+2)**2))==0
    assert S.factor((t*D-N).subs(t,td)-(45*x*x*z-30*x*z+3*x+6*z-2)/(3*(3*x-1)))==0
    Z=(2-3*x)/(3*(15*x*x-10*x+2))
    assert S.factor((t*D-N).subs({t:td,z:Z},simultaneous=True))==0
    V3=(x+y)/90-x*y/40+t*R70
    difference=Q(1,7)+W(P4)-Q(1,6)+4*V3
    assert S.factor(difference.subs({y:T,t:td,z:Z},simultaneous=True))==Q(1,900)
    print('One-dead original chronological moment identities and exact pure-child difference 1/900.')

def two_dead():
    assert S.expand(x*(3*x-2*y)-(2*x*x-y*y)-(x-y)**2)==0
    print('Two-dead actual U2/U3 and size-four bush conditions force (x-y)^2=0.')

def three_dead():
    P=X*X*(X-x)**2
    assert S.diff(P,X).subs(X,0)==S.diff(P,X).subs(X,x)==P.subs(X,x)==0
    assert S.integrate(S.diff(P,X),(X,0,x))==0
    print('Minimal truthful B4 ancestor primitive has the required double endpoint root.')

if __name__=='__main__':one_dead();two_dead();three_dead()
