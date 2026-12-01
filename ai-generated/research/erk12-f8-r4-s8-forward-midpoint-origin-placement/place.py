"""Literal local rank/chronology identities for the resonant midpoint chart."""
from itertools import combinations
import sympy as s

F=s.Rational
Y,l,t,z,w,r,c,alpha=s.symbols('Y ell t z w r c alpha')
B=Y*(Y-1)
G=B*(Y-F(1,2))
ip=lambda f,x:s.integrate(f,(Y,0,x))
I=lambda x:s.Matrix([[x**(j+1)/F(j+1) for j in range(1,5)]])
E=lambda x:s.Matrix([[x**j for j in range(1,5)]])
def simp(f):
    return s.factor(f)
def det(rows,J):
    return simp(s.Matrix.vstack(*rows)[:,list(J)].det(method='domain-ge'))
def eq(f):
    assert simp(f)==0, simp(f)
def lag(a,b,u):
    return ((u-b)*(u-1)/((a-b)*(a-1)),(u-a)*(u-1)/((b-a)*(b-1)),
            (u-a)*(u-b)/((1-a)*(1-b)))
def profile(a,b,ratio,cc):
    return (E(b)-ratio*(1-b)/(1-a)*E(a)+cc*ratio*(b-a)/(1-a)*E(1)).applyfunc(simp)
def integral(a,b,u,ratio,cc):
    aa,bb,hh=lag(a,b,u)
    return (aa*I(a)+bb*I(b)/ratio-cc*hh*I(1)).applyfunc(simp)
def affine(a,b,ratio):
    beta=ratio*(1-b)/(1-a)
    gamma=(ip(G,b)-beta*ip(G,a))/G.subs(Y,a)
    return simp((gamma*B.subs(Y,a)-ip(B,b)+beta*ip(B,a))/ip(B,1))
def regular_zero_third():
    al=affine(l,t,r)
    cc=simp(al*(1-l)/(r*(t-l)))
    U=profile(l,t,r,cc)
    V=r*integral(l,t,0,r,cc)
    p0=l**3*r-l*l*r+l*r-4*l*t*t+2*l*t+3*t**3-t*t-t
    p1=l**3*r+l*l*r-4*l*t*t+3*t**3-t*t
    p2=l**3*r-2*l*t*t+t**3
    common=-l*t*(t-1)/((t-l)*(2*l-1)**2)
    eq(det([U,V],(0,1))-common*p0*p1/6)
    eq(det([U,V],(0,2))-common*3*p0*p2/4)
    eq(det([U,V],(1,2))-common*p1*p2/4)
    nz=-l*t*(t-l)*(2*l-1)
    eq(s.resultant(p0,p1,r)-nz*(-l+3*t-1))
    eq(s.resultant(p0,p2,r)-nz*(l*t-l+t))
    eq(s.resultant(p1,p2,r)-nz*l*t)
    # p1=p2 is impossible; p0=p1 would allow another line
    # unless tested against the true fourth column minor below.
    p3=l**4*r+l**3*r-l*t**3-3*l*t*t+2*t**3
    eq(det([U,V],(2,3))-common*3*p2*p3/10)
    eq(s.resultant(p1,p3,r).subs(t,(l+1)/3)-2*l**2*(l+1)**3*(2*l-1)**2/27)
    T=l/(1+l)
    Rt=(2*l+1)/(1+l)**3
    ct=-l*l*(l+2)/(2*l+1)
    eq(det([U,V],(0,2)).subs(t,T)+3*l**4*(l*l-l+1)*((l+1)**3*r-2*l-1)**2/(4*(l+1)**7*(2*l-1)**2))
    eq(cc.subs(t,T).subs(r,Rt)-ct)
    print('origin third, first nonhalf: true minors force t=ell/(1+ell) and R_t/R_ell=(2ell+1)/(1+ell)^3')
def half_zero_third():
    a=F(1,2)
    rr=8*t*t*(1-t)
    cc=simp(alpha*(1-a)/(rr*(t-a)))
    U=profile(a,t,rr,cc)
    V=rr*integral(a,t,0,rr,cc)
    Fa=-alpha+4*t**4-8*t**3+3*t*t
    Fb=-alpha+8*t**4-16*t**3+8*t*t-t
    Fc=-alpha+2*t**4-5*t**3+2*t*t
    # Each factor other than the quadratics is a nonzero multiple of
    # an excluded t=0, t=1 or t=1/2 clock collision.
    for J,prod in zip(combinations(range(3),2),[Fa*Fb,Fc*Fb,Fc*Fa],strict=True):
        rat=simp(det([U,V],J)/prod)
        nn,dd=s.fraction(rat)
        for f in (nn,dd):
            assert f!=0
            assert all(simp(p).as_poly(t).degree()==1 and s.solve(p,t)[0] in [0,1,a]
                       for p,m in s.factor_list(f,t)[1])
    eq(Fa-Fb+t*(t-1)*(2*t-1)**2)
    eq(Fa-Fc-t*t*(t-1)*(2*t-1))
    eq(Fb-Fc-t*(t-1)*(2*t-1)*(3*t-1))
    T=F(1,3); Rt=F(16,27); Al=F(5,81)
    assert rr.subs(t,T)==Rt and Fc.subs(t,T).subs(alpha,Al)==0
    assert cc.subs(t,T).subs(alpha,Al)==-F(5,16)
    print('origin third, first half: uneliminated second tap gives the same law (t=1/3, alpha=5/81)')
def zero_second():
    G1=l*l-4*l+1
    Z=-l*(l+1)/G1
    al=affine(l,0,r)
    cc=l*l*(l-2)/(2*l-1)
    eq(al*(1-l)/(r*(-l))-cc)
    U0=profile(l,0,s.S.One,cc)
    Vz=integral(l,0,z,s.S.One,cc)
    third=det([U0,Vz,I(z)],(0,1,2))
    print('zero-second third determinant:',third)
    ratio=simp(third/(z**3*(z-l)*(z-1)*(G1*z+l*l+l)))
    assert not ratio.has(z)
    eq(det([U0,Vz.subs(z,Z)],(0,1))-(-l**4*(l+1)**2)/(6*(2*l-1)**2))
    Q=(l+1)*(2*l-1)*(5*l*l-14*l+5)/G1**3
    eq(det([U0,Vz.subs(z,Z)],(0,1))*Q-det([U0,I(Z)],(0,1)))
    Uz=profile(l,Z,Q,cc)
    gate=det([U0,Uz,I(w),integral(l,0,w,s.S.One,cc)],range(4))
    eq(gate+l**5*w**3*(w-l)*(l-2)*(l-1)**2*(l+1)*(w-1)*(G1*w+l*l+l)**2/(10*(2*l-1)*G1**4))
    A=l**3-14*l*l+8*l-1; C=21*l*l-11*l+1
    eq(det([U0,Uz,I(s.S.One)],(0,1,2))+l**3*(l-2)*(l-1)**2*(l+1)*A/(4*G1**4))
    eq(det([U0,Uz,I(s.S.One)],(0,1,3))-l**3*(l-2)*(l-1)**2*(l+1)**2*C/(5*G1**4))
    assert s.resultant(A,C,l)==-12
    print('origin second: actual third/fourth determinants and matched-last resultant -12 verified')
def zero_third_fourth():
    T=l/(1+l); Rt=(2*l+1)/(1+l)**3; cc=-l*l*(l+2)/(2*l+1)
    Ut=profile(l,T,Rt,cc)
    U0=profile(l,0,s.S.One,cc)
    Vw=integral(l,T,w,Rt,cc)
    gate=det([Ut,U0,I(w),Vw],range(4))
    eq(gate-l**6*w*w*(w-l)*(w-1)*(l*w-l+w)*(3*(l+1)**2*w*w-4*l*l)/(30*(l+1)**4*(2*l+1)**2))
    eq(det([Ut,U0,I(s.S.One)],(0,1,2))+l**4*(3*l*l+3*l+1)/(4*(l+1)**4*(2*l+1)))
    for sg in (1,-1):
        k=sg*s.sqrt(3)
        W=2*k*T/3
        # The ratios below compare the determinant with the actual
        # row ordering V_w,U_t,U_0 and its I_w replacement.
        denom=det([Vw,Ut,U0],(0,1,2)).subs(w,W)
        numer=det([I(w),Ut,U0],(0,1,2)).subs(w,W)
        D=l*l+(23+4*k)*l/13+1; N=l*l+12*l/5+1
        de=-l**8*(4+k)*D/(24*(l+F(1,2))**2*(l+1)**5)
        ne=-F(5,9)*l**8*N/((l+F(1,2))*(l+1)**8)
        eq(denom-de); eq(numer-ne)
        eq(N-D-(41-20*k)*l/65)
        assert (41-20*k)!=0
        eq(ne/de-40*(l+F(1,2))*N/(3*(4+k)*(l+1)**3*D))
    print('origin third: regular actual fourth ratio including D_nu=0 incompatibility, both real signs')
if __name__=='__main__':
    regular_zero_third()
    half_zero_third()
    zero_second()
    zero_third_fourth()
