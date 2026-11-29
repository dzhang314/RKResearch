"""Exact rooted defect dimensions for the movable compensated eighth forward stage."""
from fractions import Fraction as Q
from functools import cache
from sympy import QQ, symbols, Poly
from sympy.polys.matrices import DomainMatrix
u=symbols('u')
K=QQ.frac_field(u)
S=K.convert
z=K.gens[0]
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
def ev(a,x):return dot(a,[O]+[x**i for i in range(1,len(a))])
def diag(a,b):return [x*y for x,y in zip(a,b)]
def e(i,n):return [S(j==i)for j in range(n)]
def power(x,n):return [O]+[x**j for j in range(1,n)]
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
assert ev(H,x)==S(Q(4,405))
A.append(add(p(integral(D4,z),7),L,ev(prim(H),z)/ev(H,x)))
mid=add(add(e(6,8),e(4,8),S(Q(-4,81))),p(R,8),-O)
mid=[S(Q(81,64))*a for a in mid]
D5=solve([power(c,5)for c in [Z,O,x,half,z]],[e(0,8),e(4,8),e(6,8),mid,e(7,8)])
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
GEN_BITS=[
   [[0,1],[-1,-6],[6,11],[-11,-6],[6]],
   [[0,-3,8],[3,12,-48],[-20,7,88],[41,-64,-48],[-24,48]],
   [[0],[-10],[40],[-55],[24]],
]
NULL_BITS=[
   [51,-756,1113,-360],[0,-99,-156,288],[0,120,-579,504],
   [0,210,-720,576],[0,240,-750,600],[0,250,-760,625],
]

def validate():
    assert [len(trees(j)) for j in range(1,8)]==[1,1,2,4,9,20,48]
    assert len(s7)==28
    pool=s6+s7
    picked=[pool[i] for i in (0,2,11,20,31)]
    assert [t[0] for t in pool]==[Z]*len(pool)
    functional=[S(Poly.from_list(list(reversed(row)),u).as_expr()) for row in NULL_BITS]
    assert all(not dot(functional,h[1:]) for h in pool)
    assert rank(s6)==3 and rank(pool)==5
    assert K.to_sympy(mat(picked[:3]).extract(range(3),range(1,4)).det()).cancel()==(-u/(2592*(2*u-1))).cancel()
    assert K.to_sympy(mat(picked).extract(range(5),range(1,6)).det()).cancel()==(u*(125*u**2-152*u+50)/(1866240*(2*u-1))).cancel()
    r=[S(6),S(72)*(2*z-1),S(120)]
    assert all([S(Poly.from_list(list(reversed(row)),u).as_expr()) for row in bits]==[a*f for f in q[1:6]] for bits,a,q in zip(GEN_BITS,r,picked))
    assert 152**2-4*125*50==-1896
    print('exact actual 8-row front: 17 low conditions; defect ranks 3/5 everywhere in the regular real chart; polynomial null profile')
if __name__=='__main__':
    validate()
