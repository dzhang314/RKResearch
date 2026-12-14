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

# The same head passes the reduced denominator pole test at each old nonzero clock.
for clock in c[1:]:
    uu=(X-theta)*(X-clock); ff=s.cancel(P/(X-clock))
    ds=s.Poly((h-uu)**2-4*ff,X); es=s.Poly(uu*(h-2*uu)-ff,X)
    assert es.degree()==2 and s.gcd(ds,es).degree()==0
    assert s.gcd(es,s.Poly(X*p,X)).degree()==0

# Construct the three-fresh continuation on the same exact head.
s0=Q(1,3); z0=Q(1,2)
us=(X-theta)*(X-s0); fs=s.cancel(P/(X-s0))
disc=s.expand((h-us)**2-4*fs)
assert s.Poly(disc,X).degree()==2 and s.gcd(disc,s.diff(disc,X))==1 and s.gcd(disc,X*p*(h-3*us))==1
w0=(h-us).subs(X,z0)
zeta=list(set(s.solve(disc-w0*w0,X))-{z0})[0]
assert zeta==Q(4293397,2780798)
hh,pp,uu,ff=[f.subs(X,zeta) for f in (h,p,us,fs)]
v=(hh-uu+w0)/2; xx=-ff; yy=ff*v
m=(3*xx**2-hh*yy)/(2*yy+hh*xx+pp)
nline=yy-m*xx
xx2=m*m+hh*m-2*xx; yy2=-(m+hh)*xx2-nline-pp
u2=-pp/xx2; v2=yy2*u2/pp; w2=hh-u2-v2
assert u2*v2*w2==pp
assert u2 == uu*disc.subs(X,zeta)/(uu*(hh-2*uu)-ff)
new=[zeta-v/(zeta-theta) for v in (u2,v2,w2)]
old=list(c); assert len(set(new+old))==9
# Recover L directly from the congruence; the leading and next-to-leading terms cancel.
freshQ=s.prod(X-v for v in new)
phi=R1/(alpha*(zeta-theta))*(X-zeta)
L=s.cancel((R1*(X-theta)*freshQ+phi*G-phi.coeff(X,1)*alpha*P)/phi)
assert s.Poly(L,X).degree()<=1 and L.subs(X,0)!=0
nodes=old+new
der=lambda i:s.prod(nodes[i]-nodes[j] for j in range(9) if i!=j)
beta=[b[i] if i<6 else 0 for i in range(9)]
beta=[beta[i]+x*phi.subs(X,x)/der(i) for i,x in enumerate(nodes)]
assert all(beta[6:]) and all(sum(beta[i]*nodes[i]**j for i in range(9))==Q(1,j+1) for j in range(6))
gnew=[L.subs(X,x) for x in new]
assert all(beta[i]*(g[i]-L.subs(X,old[i]))==-b[i]*L.subs(X,old[i]) for i in range(6))
oldh=A*C*c-C**2*c/3
oldk=A*g
M=s.Matrix([[beta[i+6]*x**j for i,x in enumerate(new)] for j in range(3)])
moment=lambda v:list(M.inv()*s.Matrix([-sum(beta[i]*old[i]**j*v[i] for i in range(6)) for j in range(3)]))
hn,kn=moment(oldh),moment(oldk)
x,y,z=new
d=beta[6]*(y-x)*(z-x)/(2*beta[7]*(z-y))
e=(beta[6]*(z-x)-beta[7]*d)/beta[8]
f=beta[7]*(z-y)/beta[8]
def solve(matrix, values):
    solution = matrix.gauss_jordan_solve(s.Matrix(values))[0]
    return list(solution.subs(dict.fromkeys(solution.free_symbols, 0)))
t3=[(),((),),((),()),(((),),)]
a1=solve(s.Matrix([W(t) for t in t3]),[x,x*x/2+gnew[0],x**3/3+hn[0],x**3/6+hn[0]/2+kn[0]])
@cache
def W1(t):
    return W(t)+(prod(sum(a1[i]*W(j)[i] for i in range(6)) for j in t),)
T4=set().union(*F[:4])
B=beta[7]*(z-y)*d
l=solve(s.Matrix([W(t) for t in T4]),[(z/(n(t)+1)-Q(1,n(t)+2))/D(t)-B*W1(t)[-1] for t in T4])
A2=[(l[j]-sum(beta[i]*(z-old[i])*A[i,j] for i in range(6))-beta[6]*(z-x)*a1[j])/(beta[7]*(z-y)) for j in range(6)]
AA=[list(A.row(i))+[0,0,0] for i in range(6)]+[a1+[0,0,0],A2+[d,0,0]]
AA.append([(beta[j]*(z-nodes[j])+(1-z)*(b[j] if j<6 else 0)-sum(beta[i]*AA[i][j] for i in range(8)))/beta[8] for j in range(9)])
assert [sum(r) for r in AA]==nodes and AA[-1][-3:]==[e,f,0]
@cache
def W9(t): return tuple(prod(v) for v in zip(*(s.Matrix(AA)*s.Matrix(W9(x)) for x in t))) if t else (1,)*9
F.append(set().union(*(extend(t) for t in F[-1])))
trees=set().union(*F)
assert len(trees)==37 and all(sum(bi*wi for bi,wi in zip(beta,W9(t)))*D(t)==1 for t in trees)
assert sum(bi*wi for bi,wi in zip(beta,W9(((),)*6)))*7!=1
print('Conic doubling: six quadrature moments, physical 37 rooted identities and nonzero seventh bush defect.')
