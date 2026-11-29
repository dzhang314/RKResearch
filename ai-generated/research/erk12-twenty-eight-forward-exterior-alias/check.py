"""Exterior remerging of the movable eighth forward row; exact derivative ranks."""
from fractions import Fraction as Q
from functools import cache
from sympy import QQ, symbols, Poly, CRootOf, expand, integrate
from sympy.polys.matrices import DomainMatrix
u=symbols('u')
K=QQ.algebraic_field(CRootOf(24*u**3-55*u**2+40*u-10,0))
S=K.convert
z=S(K.ext)
O=S(1);Z=S(0)
def p(a,n):return a+[Z]*(n-len(a))
def dot(a,b):return sum((x*y for x,y in zip(a,b)),Z)
def add(a,b,s=O):return [x+s*y for x,y in zip(a,b)]
def m(a,b):
 out=[Z]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):out[i+j]+=x*y
 return out
def prim(a):return [Z]+[u/S(i+1)for i,u in enumerate(a)]
def ev(a,x):return dot(a,[x**i for i in range(len(a))])
def diag(a,b):return [x*y for x,y in zip(a,b)]
def e(i,n):return [S(j==i)for j in range(n)]
def power(x,n):return [x**j for j in range(n)]
def apply(D,a):return [dot(row,a)for row in D]
def integral(D,x):return [ev(prim(list(row)),x)for row in zip(*D)]
def form(D,x):return [ev(list(row),x)for row in zip(*D)]
def mat(a):return DomainMatrix(a,(len(a),len(a[0])),K)
def rank(a):return mat(a).rank()
def solve(a,b):return mat(a).inv().matmul(mat(b)).to_list()
x=S(Q(1,3));half=S(Q(1,2))
A=[list(map(S,a))for a in [[],[Q(1,4)],[0,Q(1,2)],[1,-2,2],
 [Q(1,6),0,Q(2,3),Q(1,6)],[Q(k,162)for k in [11,48,-4,-5,4]]]]
R=[S(a)for a in [0,0,Q(-64,81),Q(-4,81),0,1]]
M=[S(a)for a in [Q(1,6),0,Q(2,3),Q(1,6),0,0]]
Reg=lambda n:add(add(power(x,n),power(half,n),S(Q(-64,81))),[O]*n,S(Q(-4,81)))
D4=solve([power(Z,4),power(O,4),[O/S(j+1)for j in range(4)],Reg(4)],[e(0,6),e(4,6),M,R])
A.append(integral(D4,x))
L=add(e(6,7),p(form(D4,x),7),-O)
# H=X^4-... monic mean-zero, Q-polynomial formula and its primitive.
v=[-O,2*O];v2=m(v,v)
H=[-S(Q(1,16))*a for a in m(add([O,Z,Z],v2,-O),add(add(v2,p(v,3),S(Q(4,15))),[S(Q(1,5)),Z,Z],-O))]
Spl=[S(Q(3,2))*a for a in m(add([O,Z,Z],v2,-O),[S(Q(2,3)),S(Q(2,3))])]
kappa=prim(add(p(Spl,5),H,-S(120)))
assert not ev(kappa,z) and ev(H,x)==S(Q(4,405))
assert [K.to_sympy(t)for t in kappa]==[0,0,10,-40,55,-24]
pol=Poly(24*u**3-55*u**2+40*u-10,u)
assert pol.is_irreducible and pol.count_roots()==1
assert pol.eval(Q(1175,1000))<0<pol.eval(Q(1176,1000))
r=symbols('r')
sigma1=u**2*(u-1)**2
sigma2=u*(u-1)*(u-Q(1,2))*(u-r)
assert expand(integrate(sigma1+4*sigma2,(u,0,u))-u**2*(u-r)*(u-1)**2)==0
assert integrate(sigma1-sigma2,(u,0,1))==Q(1,24)
A.append(add(p(integral(D4,z),7),L,ev(prim(H),z)/ev(H,x)))
mid=add(add(e(6,8),e(4,8),S(Q(-4,81))),p(R,8),-O)
mid=[S(Q(81,64))*a for a in mid]
D5=solve([power(c,5)for c in [Z,O,x,half,z]],[e(0,8),e(4,8),e(6,8),mid,e(7,8)])
assert p(A[7],8)==integral(D5,z), (A[7],integral(D5,z))
clocks=[sum(row,Z)for row in A]
assert clocks==[Z,S(Q(1,4)),half,O,O,x,x,z]
@cache
def sz(t):return 1+sum(map(sz,t))
@cache
def fac(t):
 a=sz(t)
 for q in t:a*=fac(q)
 return a
@cache
def trees(n):
 if n==1:return ((),)
 all0=[t for m in range(1,n)for t in trees(m)]
 def forests(k,i):
  if not k:
   yield ()
  else:
   for j in range(i,len(all0)):
    q=all0[j]
    if sz(q)>k:break
    for r in forests(k-sz(q),j):yield (q,)+r
 return tuple(forests(n-1,0))
@cache
def coeff(t):
 v=[O]*len(A)
 for u in t:v=diag(v,apply(A,coeff(u)))
 return v
def rho(t):
 n=sz(t)
 return add([Z]*(n-1)+[S(Q(n,fac(t)))],p(apply(D5,coeff(t)),n),-O)
assert all(not a for n in range(1,6)for t in trees(n)for a in rho(t))
s6=[p(rho(t),7)for t in trees(6)]
s7=[rho(t)for t in trees(7)if len(t)>1]
assert [len(trees(j))for j in range(1,8)]==[1,1,2,4,9,20,48]
assert len(s7)==28
assert all(not ev(f,Z) and not ev(f,z)for f in s6+s7)
assert rank(s6)==3 and rank(s6+s7)==5
# Independent exact check of the one new exterior node's mesh property at parameter zero.
X=[Z,O]; weight=m(m(X,[O,-O]),[z,-O]); mom=lambda j: ev(prim([Z]*j+weight),O)
G=[[mom(i+j)for j in range(5)]for i in range(5)]
poly=[a[0]for a in solve(G,[[-mom(i+5)]for i in range(5)])]+[O]
assert all(ev(prim([Z]*i+m(poly,weight)),O)==Z for i in range(5))
for t in trees(6):
    assert ev(rho((t,)),z)==ev(prim(rho(t)),z)
print('exact cubic bracket, literal exterior alias, 17 low conditions, actual defect ranks 3/5, and exterior unary primitive verified')
