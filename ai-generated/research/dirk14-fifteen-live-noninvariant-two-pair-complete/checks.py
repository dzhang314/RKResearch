import sympy as S
from sys import argv
mode=argv[1]
assert mode in ('standard','direct')
x,A,M=S.symbols('x A M');K=S.QQ.frac_field(A,M)
P=lambda p:S.Poly(p,x,domain=K);X=P(x);o=P(1);s=-1
U=P((280*A*x**3-420*A*x*x+180*A*x-20*A+35*M*x**3-60*M*x*x+30*M*x-4*M+3360*x**4-8400*x**3+7200*x*x-2400*x+240)/3360)
V=(X-o)*U
N=P(sum(V.nth(j)*S.Rational(2,k+2)*x**(j-k-1)for j in range(1,6)for k in range(j)))
K4=(s-7)*(s-6)*(s-5)*(s-4)
Q=P(2*(M+12*s-48)+3*(s-4)*(M+12*s-68)*x+(s-5)*(s-4)*(M+12*s-108)*x*x
       +(s-6)*(s-5)*(s-4)*(M+12*s-228)*x**3/12-K4*x**4)
W=(X*Q).mul_ground(K4*(s-3)/(A*M*s*(s-1)))
assert (N*W-X)%V==P(0) and W.eval(0)==0
if mode=='direct':assert W==X*N.invert(V)
def J(p):
    if mode=='standard':
        return P(sum(c*x**(i+1)/(i+1) for (i,),c in p.terms()))
    return P(S.integrate(p.as_expr(),(x,0,x)))
R=lambda p:(N*J(p).exquo(X))%V
f=X*V;m=(X-o)*W
Qf,Qm=R(X*f),R(X*m)
assert J(f).eval(1)==J(X*f).eval(1)==J(X*m).eval(1)==0
assert Qf.degree()<=4 and Qm.degree()<=4
assert Qf.eval(1)==Qm.eval(1)==0
assert J(J(f)).degree()==8 and J(J(f)).rem(X**3*(X-o)**3)==P(0)
print('After the first live own-fifth copy: two genuine next-grade endpoint zeros and triple roots of the degree-eight primitive.')
same=lambda a,b:S.cancel(a-b)==0
L=5*A+M-60
assert same(U.eval(0),-L/840)
assert same(Qf.eval(0),L*(20*A+13*M-420)/3556224000)
assert same(Qm.eval(0),L*(13*M-420)/(630*A*M))
print('A second origin would force both guarded linear factors zero, hence the forbidden A=0.')
