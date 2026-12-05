import sympy as S
from sys import argv
mode=argv[1]
assert mode in ('standard','direct')
x,a,A,M,s=S.symbols('x a A M s')
def mk(*params):
    K=S.QQ.frac_field(*params) if params else S.QQ
    return lambda p:S.Poly(p,x,domain=K)
def same(a,b):assert S.cancel(a-b)==0
def J(p):
    if mode=='standard':
        return S.Poly(sum(c*x**(i+1)/(i+1) for (i,),c in p.terms()),x,domain=p.domain)
    return S.Poly(S.integrate(p.as_expr(),(x,0,x)),x,domain=p.domain)
P=mk(a);X=P(x);o=P(1)
U3=P(x**3+a*x*x-(a+S.Rational(6,7))*x+a/5+S.Rational(8,35))
U=(X-o)*U3
for k in (1,2):same(J(X**k*U).eval(1),0)
N=P(sum(U.nth(j)*x**(j-k-1)/S.Integer(k+2)for j in range(1,5)for k in range(j)))
W=P(-420*x*(x-1)*(5*x*x-5*x+1))
assert W.eval(0)==W.eval(1)==0
assert (N*W-X*(X-o))%U3==P(0)
if mode=='direct':assert W==X*(X-o)*N.invert(U3)
Nh=(N*(X-o).invert(U3))%U3
R=lambda p:(Nh*J(p).exquo(X))%U3
f=X*U
Rf,RW=R(f),R(W)
assert Rf.degree()<=1 and RW.degree()<=2
assert J(f).eval(1)==J(W).eval(1)==0
assert J(f)*RW-J(W)*Rf==(X**2*(X-o)**2*U3).mul_ground(-S.Rational(1,12))
print('Proper copy between fourth and fifth: normalized three-donor reciprocal and exact explicit-fifth cross exclusion.')
# Dead-fifth mesh, endpoint residuals.
P=mk(A,M);X=P(x);o=P(1)
ad=A/2-M/14-S.Rational(19,7);bd=(-6*A+M+18)/7
U=P(x**4+ad*x**3+bd*x*x+(-6*ad/5-6*bd/5-S.Rational(8,7))*x+2*ad/5+3*bd/10+S.Rational(3,7))
N=P(sum(U.nth(j)*x**(j-k-1)/S.Integer(k+2)for j in range(1,5)for k in range(j)))
W=P(x*(840*(M+8)-1680*(3*M+34)*x+8400*(M+18)*x*x-4200*(M+38)*x**3+58800*x**4)/(A*M))
assert (N*W-X)%U==P(0)
R=lambda p:(N*J(p).exquo(X))%U
RW,RXW=R(W),R(X*W);B=X*RW-RXW
same(B.eval(1),(7*M+16)/(210*M))
same(RW.eval(1),-(3*M+4)/(30*M))
same(RW.eval(1).subs(M,-S.Rational(16,7)),-S.Rational(1,24))
same(U.eval(0),-(4*A-M-8)/70)
same(RW.eval(0),(3*M+14)*(4*A-M-8)/(30*A*M))
same(RXW.eval(0),-(7*M+26)*(4*A-M-8)/(210*A*M))
assert (3*M+14).subs(M,-S.Rational(26,7))!=0
print('Dead fifth: added origin and copied own clock force incompatible endpoint multipliers when copy is explicit.')
# Live-fifth mesh.
P=mk(A,M,s);X=P(x);o=P(1);K4=(s-7)*(s-6)*(s-5)*(s-4)
ad=(A*s-7*A-M-12*s+228)/(12*(s-7));bd=(A*s-6*A-M-12*s+108)/((s-7)*(s-6))
cd=6*(-6*ad*(s-7)+bd*(s-7)*(s-6)+40)/((s-7)*(s-6)*(s-5))
gd=6*(-8*ad*(s-7)+bd*(s-7)*(s-6)+60)/K4
U=P(x**4+ad*x**3+bd*x*x+cd*x+gd);V=(X-o)*U
n=lambda k:S.rf(2,k)/S.rf(2-s,k)
N=P(sum(V.nth(j)*n(k)*x**(j-k-1)for j in range(1,6)for k in range(j)))
Q=P(2*(M+12*s-48)+3*(s-4)*(M+12*s-68)*x+(s-5)*(s-4)*(M+12*s-108)*x*x
       +(s-6)*(s-5)*(s-4)*(M+12*s-228)*x**3/12-K4*x**4)
W=(X*Q).mul_ground(K4*(s-3)/(A*M*s*(s-1)))
assert (N*W-X)%V==P(0)
R=lambda p:(N*J(p).exquo(X))%V
f=X*V;Rf=R(f);RW=R(W);RXW=R(X*W);B=X*RW-RXW
u0fac=A*s-4*A-M-12*s+48
same(U.eval(0),2*u0fac/K4)
same(RW.eval(0),(M+12*s-28)*u0fac/(5*A*M*(s-2)))
same(RXW.eval(0),(7*M+84*s-156)*u0fac/(105*A*M*(s-2)*(s-1)))
assert (M+12*s-28).subs(M,S.Rational(156,7)-12*s)!=0
same(B.eval(1),(s+1)*(s+2)*(7*M+24*s-96)/(210*M*(s-2)*(s-1)))
same(RW.eval(1),(s+1)*(M+2*s-8)/(5*M*(s-2)))
br=7*A*s*s-35*A*s+28*A-7*M*s-14*M-24*s*s+48*s+192
same(Rf.eval(1),-A*s*(s+1)*br/(210*K4*K4*(s-3)*(s-2)))
same(br.subs(s,-2),126*A)
same(br.subs(M,(96-24*s)/7),7*A*(s-4)*(s-1))
print('Live fifth: later origin excluded, and a proper own-fifth copy forces sigma=-1 with explicit diagonal.')
P=mk(A,M);X=P(x);o=P(1)
U=P(U.as_expr().subs(s,-1));V=(X-o)*U
N=P(N.as_expr().subs(s,-1));W=P(W.as_expr().subs(s,-1))
if mode=='direct':assert W==X*N.invert(V)
assert (N*W-X)%V==P(0)
f=X*V;Tmark=(X-o)*W
R=lambda p:(N*J(p).exquo(X))%V
Rf,RM=R(f),R(Tmark);Qf,QM=R(X*f),R(X*Tmark)
assert J(X*f).eval(1)==J(X*Tmark).eval(1)==0
assert max(Rf.degree(),RM.degree())<=3 and max(Qf.degree(),QM.degree())<=4
assert Qf.eval(1)==QM.eval(1)==0
Bf=X*Rf-Qf;BM=X*RM-QM;Gf=J(J(f));GM=J(J(Tmark))
assert Gf*BM-GM*Bf==(X**3*(X-o)**4*U).mul_ground((M-20)/(84*M))
print('Actual grade-eight endpoint refund: undivided cross factor forces M=20.')
P=mk(A);X=P(x);o=P(1)
U=P(U.as_expr().subs(M,20));V=(X-o)*U;N=P(N.as_expr().subs(M,20));W=P(W.as_expr().subs(M,20))
f0=X*U;f=X*V;Tmark=(X-o)*W
R=lambda p:(N*J(p).exquo(X))%V
Rf,RM, RW,R0=map(R,(f,Tmark,W,f0));Bf=X*Rf-R(X*f);BM=X*RM-R(X*Tmark);Gf=J(J(f));GM=J(J(Tmark))
cross=f*(J(Tmark)*Bf-Gf*RM)*Bf-(J(f)*Bf-Gf*Rf)*(X-o)*(W*Bf-Gf)
assert cross==(X**4*(X-o)**6*U**2*P((A+9*x-8)**2)).mul_ground(-S.Rational(1,995742720))
z=(8-A)/9
same(U.eval(z),(A-8)*(A+1)*(14*A*A-98*A+131)/367416)
same(BM.eval(z),-(A-8)*(A+1)**2/10206)
h=S.cancel(GM.eval(z)/BM.eval(z))
same(h,-3920*(A-8)**2*(A+1)*(2*A-7)/6561)
same(J(f).eval(z)-h*Rf.eval(z),0)
same(J(W).eval(z)-h*RW.eval(z),
    560*(A-8)**2*(A+1)*(5*A-4)*(14*A*A-98*A+131)/(531441*A))
same(J(f0).eval(z)-h*R0.eval(z),
    (A-8)**3*(A+10)*(14*A*A-98*A+131)/5356925280)
print('Sixth explicit at z=(8−A)/9. Two zero taps from the actual commutators would force incompatible A=4/5 and A=−10.')
