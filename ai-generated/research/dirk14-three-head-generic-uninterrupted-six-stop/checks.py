import sympy as S
from sys import argv
mode=argv[1]
assert mode in ('standard','direct')
x,A,M,s=S.symbols('x A M s')
def same(a,b):assert S.cancel(a-b)==0
def J(p):
    if mode=='standard':
        return S.Poly(sum(c*x**(i+1)/(i+1) for (i,),c in p.terms()),x,domain=p.domain)
    return S.Poly(S.integrate(p.as_expr(),(x,0,x)),x,domain=p.domain)
def ev(p,q0,q1,deg):
    assert p.degree()<=deg
    return S.expand(sum(c*(-q0)**i*q1**(deg-i)for (i,),c in p.terms()))
# Return the common scalar and marked comparisons.
def probes(U,N,W,mod):
    P=lambda q:S.Poly(q,x,domain=U.domain)
    X=P(x);o=P(1);f0=X*U;f=(X-o)*f0
    R=lambda p:(N*J(p).exquo(X))%mod
    R0,Rf,RW,RXW=map(R,(f0,f,W,X*W))
    assert R0.degree()<=2 and max(Rf.degree(),RW.degree(),RXW.degree())<=3
    B=X*RW-RXW;G=J(J(W))
    Af=J(f)*B-G*Rf;A0=J(f0)*B-G*R0
    C=f*(J(W)*B-G*RW)*B-Af*(W*B-G)
    return X,o,f0,f,B,G,Af,A0,C
# Dead fifth. Four donor weights integrate x dx through degree five.
K=S.QQ.frac_field(A,M);P=lambda q:S.Poly(q,x,domain=K);X=P(x);o=P(1)
a=A/2-M/14-S.Rational(19,7);b=(-6*A+M+18)/7
U=P(x**4+a*x**3+b*x*x+(-6*a/5-6*b/5-S.Rational(8,7))*x+2*a/5+3*b/10+S.Rational(3,7))
for k in (1,2):same(J(X**k*U).eval(1),0)
same(14*a+7*b+20,A);same(84*a+49*b+102,M);same(U.eval(1),A/70)
N=P(sum(U.nth(j)*x**(j-k-1)/S.Integer(k+2)for j in range(1,5)for k in range(j)))
Wnum=P(x*(840*(M+8)-1680*(3*M+34)*x+8400*(M+18)*x*x
             -4200*(M+38)*x**3+58800*x**4))
assert Wnum.eval(0)==Wnum.eval(1)==0
assert Wnum.exquo(X*(X-o)).degree()==3 and Wnum.LC()==58800
assert (N*Wnum-X.mul_ground(A*M))%U==P(0)
W=Wnum.mul_ground(1/(A*M))
if mode=='direct':assert W==X*(X-o)*(N*(X-o)).invert(U)
X,o,f0,f,B,G,Af,A0,C=probes(U,N,W,U)
assert J(f).eval(1)==J(W).eval(1)==J(X*W).eval(1)==0
q0=-(7*M+26)*(7*M+36);q1=280*(M+3);q=P(q0+q1*x)
assert C==(X**4*(X-o)**4*U**2*q).mul_ground(10/(3*A*A*M*M))
same((q0+q1)+(7*M+6)*(7*M+16),0)
assert q0.subs(M,-3)!=0
L=7*M+16;Omega=245*A*M+420*A+49*M*M+154*M+96
B0=B.mul_ground(210*A*M)
P0=Af.exquo(X**2*(X-o)**2*U).mul_ground(420*A*M)
Q0=A0.exquo(X**2*(X-o)*U).mul_ground(420*A*M)
assert Q0-P0==X.mul_ground(A*L)
D0=B0.mul_ground(2*A*L)-P0*Q0
same(ev(D0,q0,q1,4),-1600*(M+3)**2*(7*M+6)*(7*M+16)**3*(7*M+26)**2*Omega)
same(ev(B0,q0,q1,3),120*(M+3)*(7*M+16)**2*(7*M+26)**2*Omega)
g=P(-M+10*x-8)
assert G==(X**3*(X-o)**3*g).mul_ground(140/(A*M))
same(ev(g,q0,q1,1),30*(7*(M+3)**2+25))
print('Dead fifth: exact reciprocal guard and undivided primitive/commutator factors; surviving sixth would violate a positive quadratic.')
# Live fifth. Five normalized barycentric moments, excluding sigma=0,1,...,7 mathematically.
K=S.QQ.frac_field(A,M,s);P=lambda q:S.Poly(q,x,domain=K);X=P(x);o=P(1)
K4=(s-7)*(s-6)*(s-5)*(s-4)
a=(A*s-7*A-M-12*s+228)/(12*(s-7))
b=(A*s-6*A-M-12*s+108)/((s-7)*(s-6))
c=6*(-6*a*s+42*a+b*s*s-13*b*s+42*b+40)/((s-7)*(s-6)*(s-5))
d=6*(-8*a*s+56*a+b*s*s-13*b*s+42*b+60)/K4
U=P(x**4+a*x**3+b*x*x+c*x+d);V=(X-o)*U
same(-12*a*(s-7)+b*(s-7)*(s-6)+120,A)
same(-12*a*(s-7)*(s-6)+b*(s-7)**2*(s-6)+108*s-612,M)
n=lambda k:S.rf(2,k)/S.rf(2-s,k)
for k in (0,1):same(sum(V.nth(j)*n(j+k)for j in range(6)),0)
m=lambda k:n(k+1)-n(k)
same(m(0)*m(2)-m(1)**2,2*s*s*(1-s)/((2-s)**2*(3-s)**2*(4-s)))
N=P(sum(V.nth(j)*n(k)*x**(j-k-1)for j in range(1,6)for k in range(j)))
Q=P(2*(M+12*s-48)+3*(s-4)*(M+12*s-68)*x
   +(s-5)*(s-4)*(M+12*s-108)*x*x
   +(s-6)*(s-5)*(s-4)*(M+12*s-228)*x**3/12-K4*x**4)
assert Q.degree()==4
same(Q.LC(),-K4)
Wnum=X*Q.mul_ground(K4*(s-3));Wden=A*M*s*(s-1)
assert (N*Q.mul_ground(K4*(s-3)))%V==P(Wden)
W=Wnum.mul_ground(1/Wden)
if mode=='direct':assert W==X*N.invert(V)
print('Live fifth: guarded hypergeometric donor quartic, five-node reciprocal, and all specialization denominators checked.')
X,o,f0,f,B,G,Af,A0,C=probes(U,N,W,V)
F1=7*M+84*s-156
F2=7*(s-2)*M+84*s*s-444*s+432
F3=(s-8)*M+12*(s-3)*(s-4)
q0=F1*F2;q1=-420*(s-1)*F3
L=7*M+24*s-96;S2=7*M*(s-2)+84*s*s-84*s+72
T=7*M*(s-2)+12*(s-3)*(s-4)
Omega=35*(s-1)*T*A+L*S2
factor=K4*K4*(s-3)/(8820*s*(s-2)**2*(s-1)**3*A*A*M*M)
assert C==(X**4*(X-o)**4*U**2*P(q0+q1*x)).mul_ground(factor)
same(q0+q1,L*S2)
same(F3.subs(M,S.solve(F1,M)[0]),240*(s-1)/7)
same(F3.subs(M,S.solve(F2,M)[0]),360*(s-4)*(s-1)/(7*(s-2)))
d0=210*A*M*(s-2)*(s-1)
B0=B.mul_ground(-d0)
P0=Af.exquo(X**2*(X-o)**2*U).mul_ground(-d0)
Q0=A0.exquo(X**2*(X-o)*U).mul_ground(-d0)
assert Q0-P0==X.mul_ground(-A*L)
D0=B0.mul_ground(A*L)+P0*Q0
same(ev(D0,q0,q1,4),3600*L**3*F1**2*F3**2*S2*Omega)
same(ev(B0,q0,q1,3),360*(s-2)*L**2*F1**2*F3*Omega)
# Gp = J²(X Q)/X³, independent of A. Use an exact homogeneous evaluation
# at the forced sixth and eliminate A only with its earned linear guard.
Gp=J(J(X*Q)).exquo(X**3)
assert G==(X**3*Gp).mul_ground(K4*(s-3)/Wden)
u0=ev(U,q0,q1,4);g0=ev(Gp,q0,q1,4)
# The combination vanishes after Omega=0; U is affine in A so avoid
# any huge expanded bivariate resultant and check via coefficient clearing.
comb=L**2*K4*T*u0+7*M*F2**2*(s-1)*g0
ca=S.diff(comb,A);cb=comb.subs(A,0)
same(S.diff(comb,A,2),0)
same(35*(s-1)*T*cb-L*S2*ca,0)
print('Live fifth: primitive/commutator factors and guarded homogeneous elimination force the sixth clock into the donor hull.')
