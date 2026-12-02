"""Exact adjacent residual and final contact identities."""
from sympy import QQ, Symbol, Rational as Q, Matrix, expand, factor, solve, integrate
n,j,x,y,a,b,m=map(Symbol,'n j x y a b m'.split())
L=lambda u:a+b*u
C=expand(m*(n*L(n)-1)-y*(1+n*m)*L(n-1))
assert C.coeff(n,2)==b*m-b*m*y
assert expand(C.subs(b,0)).coeff(n,1)==a*m-a*m*y
assert C.subs({a:0,b:0})==-m
D=expand((n*m-1)*(n*a-1-y*((n-1)*b+a*((n-1)*m-1)/(m*x)))+(n*b+1)*n*m*x)
assert factor(D.coeff(n,2)-m*(x-y)*(a+b*x)/x)==0
E=expand(D.subs(a,-b*x))
assert factor(E.coeff(n,0)-(1+y*b/m))==0
assert factor(E.coeff(n,1)-(x*(b+m)-m-y*b))==0
print('Both original degree-two next-regular gates close by coefficient comparison')

# Original size-four (first three test terms) shifted recurrences.
def d(k,W,a,b):return (k+1)*(a*W[k-1]+b*W[k])
def gates(W,a,b,y):
    return [d(k+1,W,a,b)-y*d(k,W,a,b)-(W[k]-W[k+1])for k in (1,2,3)]
A=gates([0,0,1,4*x,10*x*x],a,b,y)
assert factor(A[0])==3*b+1
ap=(1+4*x/3-y)/4
assert factor(A[1].subs({b:-Q(1,3),a:ap}))==0
assert factor(A[2].subs({b:-Q(1,3),a:ap})-(x-y)*(1-y))==0
w=Symbol('w')
A=gates([w,0,1,0,0],a,b,y)
assert factor(A[2])==-4*a*y
assert factor(A[0].subs(a,0))==3*b+1
assert factor(A[1].subs({a:0,b:-Q(1,3)}))==y-1
B=gates([w,0,0,1,0],a,b,y)
assert B[0]==-2*a*w*y
assert B[1]==4*b+1
assert factor(B[2].subs(b,-Q(1,4)))==5*a+y-1
assert factor(30*(2*(3+y)/12-Q(1,3))-12*y*(3+y)/12-6)==-(y-1)**2
print('Separate original singular and actual-zero moments: same-contact collision or propagated exact profile')

A,B,C=map(Symbol,'A B C'.split())
P=n*((1-y)*A+(n-y*(n-1))*B)-C
assert expand(P).coeff(n,0)==-C and expand(P).coeff(n,3)==0
print('Honest q with four earlier regulars: original next equations are a quadratic with nonzero constant')

X,T,q,k=map(Symbol,'X T q k'.split())
H=X*(X-1)*(2*X-1)
F=integrate(H,X); G=integrate(H*(2*X-1)**2,X)
assert expand(F-X*X*(X-1)**2/2)==0
assert factor(G-F*(1+Q(8,3)*X*(X-1)))==0
assert factor(G/F-Q(1,3))==Q(2,3)*(2*X-1)**2
w=T**3*(1-T)
aa,bb=map(Symbol,'aa bb'.split())
J=T*T+aa*T+bb
K=J.subs(solve([integrate(w*J,(T,0,1)),integrate(w*T*J,(T,0,1))],[aa,bb]))
P=(T-q)*(T-k)
N=integrate(w*K*K,(T,0,1))
assert N>0 and factor(integrate(w*P*P,(T,0,1))-N-integrate(w*(P-K)**2,(T,0,1)))==0
print('True two-source primitive ratio and double-contact scalar integral at most',-N)
