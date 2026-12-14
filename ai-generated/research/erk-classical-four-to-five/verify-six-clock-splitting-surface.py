from math import prod
import sympy as s
from functools import cache
Q=s.Rational
rows=['','1/3','-103/160 183/160','50629/33990 14261/11330 -2392/1545','801/515 347913/66950 -13648/2575 -693/13390','10303/12978 180575/1237236 0 10825/112476 -25/693']
A=s.Matrix([[Q(v) for v in line.split()]+[0]*(6-i) for i,line in enumerate(rows)])
b=s.Matrix([[Q(v) for v in '55/504 81/208 40/189 -1375/6552 125/3024 11/24'.split()]])
@cache
def extend(t):
    out={tuple(sorted(t+((),)))}
    for i,x in enumerate(t):
        for e in extend(x): out.add(tuple(sorted(t[:i]+(e,)+t[i+1:])))
    return out
F=[{()}]
for j in range(1,5): F.append(set().union(*(extend(t) for t in F[-1])))
assert list(map(len,F))==[1,1,2,4,9]
n=lambda t:1+sum(map(n,t))
D=lambda t:n(t)*prod(map(D,t))
@cache
def W(t): return tuple(prod(v) for v in zip(*(A*s.Matrix(W(x)) for x in t))) if t else (1,)*6
trees=set().union(*F)
assert all((b*s.Matrix(W(t)))[0]*D(t)==1 for t in trees)
one=s.ones(6,1); c=A*one
C=s.diag(*c); g=A*c-C*c/2
h=A*C*c-C**2*c/3
k=A*g
assert s.Matrix.hstack(g,C*g,h,k).rank()==3
assert s.Matrix.hstack(*(s.Matrix(W(t)) for t in set().union(*F[:4]))).rank()==6
assert (b*C**5*one)[0]==Q(1,6)
X=s.Symbol('X'); P=s.prod(X-v for v in c[1:]); G=s.interpolate(list(zip(c[1:],g[1:])),X)
R1=(b*C**3*g)[0]
theta=c[1]-b[1]*g[1]*s.diff(P,X).subs(X,c[1])/R1
assert all(b[i]*g[i]*s.diff(P,X).subs(X,c[i])==R1*(c[i]-theta) for i in range(1,6))
alpha,beta,chi=[G.coeff(X,j) for j in (4,3,2)]
S=-s.expand(P).coeff(X,4); E=s.expand(P).coeff(X,3)
assert beta+alpha*S==alpha*theta
C0=chi-alpha*E; h=s.expand((3*X+theta)*(X-theta)+(beta*X-C0)/alpha); p=s.expand((X-theta)*P)
assert theta==Q(-7,27) and alpha==Q(-405,352) and C0==Q(-2357,704)
assert h==s.expand((21870*X**2-30429*X-21703)/7290)
assert s.Poly(h**3-27*p,X).degree()==4
assert s.gcd(h,p)==1
print('17 rooted conditions and precision five, ranks 3/6, exact Tate coefficients and discriminant order 2 at infinity')
