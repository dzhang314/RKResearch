"""Original causal polynomials and the exact row-four/row-five conflict."""
import sympy as S
from sympy.polys.fields import field
from sympy.polys.rings import ring
from fractions import Fraction as F

def primitive_end():
    Y,t,P,Q=S.symbols("Y t P Q")
    I=lambda f,x:S.integrate(f,(Y,0,x))
    sig=Y**3-Q*Y**2-P*Y
    # Common normalized first scalar abscissa 1.
    pp=F(1,2)-2*Q/3
    sigma=sig.subs(P,pp)
    assert I(sigma,1)==0 and S.factor(sigma.subs(Y,1)+(2*Q-3)/6)==0
    assert S.factor(I(sigma,t)-t**2*(t-1)*(-4*Q+3*t+3)/12)==0
    J=(P*Q*Y+(Q**2+3*P)*Y*Y).subs(P,pp)
    f=(Y-1)*sigma
    g=J-J.subs(Y,1)*sigma/sigma.subs(Y,1)
    d=S.factor(I(f,t)*I(g,1)-I(g,t)*I(f,1))
    assert S.factor(d-t**2*(5*Q-6)*(t-1)**2*(4*Q-3*t-3)/180)==0
    assert S.factor(I(f,1)+(5*Q-6)/180)==0
    assert S.factor(I(g,1)+(5*Q-6)/12)==0
    assert S.factor((Q**2+3*P).subs(P,pp)-(Q-1)**2-F(1,2))==0
    assert S.factor((Q**2+4*P).subs({Q:3*(t+1)/4,P:-t/2})-(9*t**2-14*t+9)/16)==0
    print('exact first scalar invariants verified for the live-first and dark-first cases')

def original_rows():
    K,a,b,P,Q=field('a,b,P,Q',S.QQ);R,X=ring('X',K)
    sig=X**3-Q*X*X-P*X
    at=lambda f,x:f.evaluate(X,x)
    d_a=-a*a/2
    # Rank-three quotient congruence says m + n Q/3 = 0.
    n=d_a/(a*(a-Q/3))
    m=-n*Q/3
    d_b=b*(m+n*b)
    assert d_b
    u=(d_b+b*b/2)/a
    L=at(sig,a)/d_a+(X-a)*(at(sig,b)/d_b-at(sig,a)/d_a)/(b-a)
    E=2*a/3+(X-a)*(((u*a*a-b**3/3)/d_b)-2*a/3)/(b-a)
    F=(X-a)*u*d_a/(d_b*(b-a))
    U=(X*X/2)*L+sig
    V=(X**3/3)*L+E*sig
    # Original row tests are on its unmodified c, c², and d columns.
    P4=F*sig-m*U-n*V
    node4=X*(X-a)*(X-b)
    R4=P4.exquo(node4)
    want=P*Q-(6*P+Q**2)*X
    assert R4==want/(2*(-Q+3*a)*(-Q+3*b))
    print('exact original row-four quotient:',R4)
    # At a real guarded solution, PQ != 0 and 6P+Q² != 0 follow
    # before using their quotients: otherwise c=0 or row four cannot vanish.
    c=P*Q/(6*P+Q**2)
    dc=at(sig,c)/at(L,c)
    off=dc-m*c-n*c*c
    assert off
    # Original two taps A_ca,A_cb before observing the last physical row.
    t2=(at(V,c)*a-at(U,c)*a*a)/(a*b*(b-a)*at(L,c))
    t1=(at(U,c)-at(L,c)*b*t2)/(at(L,c)*a)
    assert a*t1+b*t2==at(U,c)/at(L,c)
    assert a*a*t1+b*b*t2==at(V,c)/at(L,c)
    assert t1*d_a+t2*d_b==at(F,c)*dc
    G2=((t1*a*d_a+t2*b*d_b)/dc-a*at(F,c))/((c-a)*(c-b))
    G=a*F+G2*(X-a)*(X-b)
    z2=(a*b*d_b-b*a*d_a)/(a*b*(b-a))
    z1=d_a-a*z2
    extra=c*dc-z1*c-z2*c*c
    # Last original tap on row c is P4(X)/(off L(X)).
    P5=z1*U+z2*V+(extra/off)*P4-G*sig
    R5=P5.exquo(node4*(X-c))
    assert R5==want/(3*(4*P+Q**2))
    print('exact original row-five quotient:',R5)
    print('PASS: both nondiscarded literal labels are forced to coincide')
if __name__=='__main__':
    primitive_end()
    original_rows()
