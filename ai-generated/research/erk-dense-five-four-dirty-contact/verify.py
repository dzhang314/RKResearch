"""Actual root gates in Q(a,b) and independent literal forward enumeration."""
from sympy import QQ,Poly,Matrix,Rational as Q,Symbol
from sympy.polys.fields import field
from fractions import Fraction as Fr
from functools import lru_cache
from math import prod
from build import xy
K,a,b,x=field('a b x',QQ); O,Z=K(1),K(0)
head=xy(a,K(2),None,b_fixed=b,prefix=True)
L,c,d,y,QP,E,F,GG,HH=head["L"],head["c"],head["d"],head["y"],head["Q"],head["E"],head["F"],head["G"],head["H"]
nd,at,add,scale,interp,I,dt,mul=(head[k]for k in ('nd','at','plus','scale','interp','I','dt','mul'))
Delta=6*a*b-4*a-4*b+3
den=2*a*b-2*a-2*b+1
omega=(2*y)**3*(3*(2*y)**2-15*(2*y)+20)/16
P=mul([-O,O],add(scale(nd((a,b)),QP[0]/(a*b)),QP,-O))
assert P==scale(nd((Z,O,O/2)),a/(2*a-1))
assert all(not (at(P,c[i])+(c[i]-1)*d[i])for i in range(5))
raw6=I(P,x)+at(QP,x)*(P[1]+P[2]*at(E,x)+P[3]*at(GG,x)+at(HH,x)-at(F,x))
assert raw6==-a*(x-a)*(x-b)*(x-1)*(den*x+2*a*b)/(4*(2*a-1)**2*(2*b-1)*Delta)
J=[dt(row,[x*x*d for x,d in zip(c,d)])for row in L]
R=[dt(row,[x**4 for x in c])-w**5/5 for row,w in zip(L,c)]
assert J[4]==-a*(2*b-1)/24 and J[6]==omega*J[4]
mu=R[4]/J[4]
dirty=[a,b,O,y]; M4=nd(dirty)
P4=add(add([Z]*4+[O],[Z,Z]+scale(QP,-mu)),M4,-(1-mu*QP[2]))
assert not P4[4]
P3=P4[:4]
p0=-P3[0]/QP[0];p1=(O-at(P3,O))/at(QP,O)-p0
hc=I(add(add(P3,QP,p0),[Z]+QP,p1),x)-x**5/5
assert hc==-x*x*(x-1)**2*(x-y)/5
dirty_response=hc+at(QP,x)*(P3[1]+P3[2]*at(E,x)+P3[3]*at(GG,x)+p0*(QP[1]+QP[2]*at(E,x)-at(F,x))+p1*(QP[0]+QP[1]*at(E,x)+QP[2]*at(GG,x)-at(HH,x)))
fit=interp(dirty,[(R[i]-mu*J[i])/d[i]for i in (1,2,3,5)])
assert dirty_response-at(QP,x)*at(fit,x)==den*(x-a)*(x-b)*(x-1)*(x-y)**2/(5*(2*a-1)*(2*b-1)*Delta)
lower=scale(nd((1*O,y)),a*b/QP[0])
p4=add(M4,mul(QP,lower),-O)
assert p4==scale(nd((Z,O,y,O/2)),Delta)
print("genuine field raw6 ingress, raw7 clean and dirty high defects, terminal alias, contact J_y/J_1 checked")

r=xy(Fr(1,4),Fr(2),lambda x:x==0)
L=Matrix([row+[0]*(8-len(row))for row in r['L']])
D=Matrix(r['D']).T
assert r['b']==Fr(26,63) and r['y']==Fr(26,15)
assert Matrix([[Q(1,k+1)for k in range(5)]])*D==L[-1,:]
assert Matrix([[1]*5])*D==Matrix([[0]*7+[1]])
assert D[0,:]==Matrix([[1,0,0,0,0,0,0,0]])
@lru_cache(None)
def grow(t):
 return frozenset([tuple(sorted((*t,())))]+[tuple(sorted((*t[:i],v,*t[i+1:])))for i,u in enumerate(t)for v in grow(u)])
@lru_cache(None)
def size(t):return 1+sum(map(size,t))
@lru_cache(None)
def fact(t):return size(t)*prod(map(fact,t))
@lru_cache(None)
def phi(t):
 f=Matrix([1]*8)
 for a in t:f=f.multiply_elementwise(L*phi(a))
 return f
tab={1:{()}}
for n in range(2,8):tab[n]={v for t in tab[n-1]for v in grow(t)}
basis=Matrix.eye(7)
H=[]
U=[]
for n in range(1,8):
 for t in tab[n]:
  f=-D*phi(t)
  if n<=5:assert f+Q(n,fact(t))*Matrix.eye(5)[:,n-1]==Matrix([0]*5)
  elif n==6:H.append(f.col_join(Matrix([Q(6,fact(t)),0])))
  elif max(map(size,t))<=5:U.append(f.col_join(Matrix([0,Q(7,fact(t))])))
assert (sum(len(tab[n])for n in range(1,6)),len(H),len(U))==(17,20,28)
assert all(not h[0] and not sum(h) for h in H+U)
assert Matrix.hstack(*H).rank()==3 and Matrix.hstack(*(H+U)).rank()==5
print("literal rational four-dirty head: 17 low, size-six 3 from 20, plus 28 true prime-seven profile rank 5")
print("rows:",[[str(L[i,j])for j in range(i)]for i in range(8)])
