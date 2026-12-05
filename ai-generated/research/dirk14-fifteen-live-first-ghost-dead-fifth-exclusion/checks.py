import sympy as S
from math import comb,isqrt
from sys import argv
mode=argv[1]
assert mode in ('standard','direct')
x,a=S.symbols('x a')
K=S.QQ.frac_field(a)
P=lambda g:S.Poly(S.cancel(g),x,domain=K)
X=P(x)
U=P(x**4+a*x**3-(120*a+150)*x*x/70+(60*a+100)*x/70-(8*a+15)/70)
N=P((210*x**3+(210*a+140)*x*x-(220*a+345)*x+45*a+84)/420)
W=P(-1400*x*(x-1)*(2*x-1)*(7*x*x-7*x+1)/(2*a+5))
V=(X-P(1))*U; f=X*V
assert S.cancel(U.eval(1)-(2*a+5)/70)==0
assert (N*W-X)%U==P(0) and W.eval(0)==W.eval(1)==0
def J(F):
    if mode=='standard':
        return P(sum(v*x**(i+1)/(i+1) for (i,),v in F.terms()))
    return P(S.integrate(F.as_expr(),(x,0,x)))
def R(F):return (N*J(F).exquo(X))%U
assert all(J(F).eval(1)==0 for F in (f,W,X*W))
Rf=P((8*a+15)*(98*a+205)/12348000-(84*a*a+257*a+160)*x/1234800-(9*a+20)*x*x/137200)
Rw=P(-(8*a+15)/(18*(2*a+5))+(3*a+5)*x/(9*(2*a+5)))
Rxw=P((8*a+15)/(126*(2*a+5))-10*(3*a+5)*x/(63*(2*a+5))+(4*a+5)*x*x/(14*(2*a+5)))
assert R(f)==Rf and R(W)==Rw and R(X*W)==Rxw
assert Rw.degree()==1
print('Exact generic donor mark W, all fifth primitive zeros and affine R_W degree guard verified.')
p=643
assert all(p%i for i in range(2,isqrt(p)+1))
hc=[(-1)**(7-i)*comb(7,i)*comb(7+i,i) for i in range(8)]
pc=[52,-1344,10080,-33600,55440,-44352,13728]
def ev(f,z):return sum(v*pow(z,i,p)for i,v in enumerate(f))%p
roots=[z for z in range(p)if ev(hc,z)==0]
assert roots==[69,101,265,322,379,543,575] and hc[-1]%p
assert 2*8*70*420*12348000*1234800*137200*18*9*126*63*14%p
P=lambda g:S.Poly(g,x,modulus=p)
X=P(x)
def J(F):
    return P(sum(int(v)*pow(i+1,-1,p)*x**(i+1)for (i,),v in F.terms()))
def R(F,N,U):return (N*J(F).exquo(X))%U
def sylvester(F,G):
    m,n=F.degree(),G.degree()
    a,b=F.all_coeffs(),G.all_coeffs()
    rows=[[0]*i+a+[0]*(n-i-1)for i in range(n)]
    rows += [[0]*i+b+[0]*(m-i-1)for i in range(m)]
    return int(S.Matrix(rows).det(method='domain-ge'))%p
rf0=[];res=[]
for r in roots:
    q=ev(pc,r); assert q and r
    av=(-15*pow(8,-1,p)+pow(2*q,-1,p))%p
    U=P(x**4+av*x**3+(-120*av-150)*pow(70,-1,p)*x*x+(60*av+100)*pow(70,-1,p)*x+(-8*av-15)*pow(70,-1,p))
    N=P((210*x**3+(210*av+140)*x*x-(220*av+345)*x+45*av+84)*pow(420,-1,p))
    H=P(sum(v*pow(r,i,p)*x**i for i,v in enumerate(hc)))
    assert U.eval(0) and U.eval(1) and (2*av+5)%p
    if mode=='standard':
        inv=-(U-P(U.eval(0))).exquo(X).mul_ground(pow(int(U.eval(0))%p,-1,p))
    else:
        inv=X.invert(U)
    assert (X*inv)%U==P(1)
    D=(N*H*inv)%U
    assert D.degree()==2
    W=P(-1400*pow(2*av+5,-1,p)*x*(x-1)*(2*x-1)*(7*x*x-7*x+1))
    assert (N*W-X)%U==P(0)
    V=(X-P(1))*U; f=X*V
    Rf=R(f,N,U); Rw=R(W,N,U); Rxw=R(X*W,N,U)
    assert Rf.degree()<=2 and Rw.degree()==1 and Rxw.degree()<=2
    assert all(J(F).eval(1)==0 for F in (f,W,X*W))
    A=f*D*(D*J(W)-H*Rw)-(D*J(f)-H*Rf)*(D*W-H)
    B=D*J(J(W))-H*(X*Rw-Rxw)
    assert (A%V**2).is_zero and (B%V).is_zero
    A=A.exquo(V**2);B=B.exquo(V)
    assert (A.degree(),B.degree())==(6,4)
    g=int(Rf.eval(0))%p
    z=int(A.resultant(B))%p if mode=='standard' else sylvester(A,B)
    assert g and z
    rf0.append(g);res.append(z)
assert rf0==[227,463,227,441,496,528,104]
assert res==[92,294,230,446,65,496,361]
print('All seven split-prime 643 roots, all denominator guards and full quotient degrees (6,4) verified.')
print(f'R_f(0) residues: {rf0}')
print(f'Fixed-degree Sylvester resultants: {res}')
