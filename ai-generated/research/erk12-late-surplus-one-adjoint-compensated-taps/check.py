#!/usr/bin/env python3
from itertools import permutations
from math import prod
import sympy as s
y,a=s.symbols('y a')
P=y*(y-1)*(y-2);U=y**2*(y-2)**2/4
p=s.factor(y**2*(y-2)/4+y*(y-1)*(y-a)/(2*(2-a)))
Jp=s.factor(s.integrate(p,y))
c=[s.expand(p).coeff(y,j) for j in range(4)]
Ls=2*c[1]+s.Rational(4,3)*c[2]+(2-y)*c[3]
subs=[(1,-4),(2,1),(a,4/(a**2*(a-2)))]
res=[]
for lam,u in subs:
 assert s.factor((u*p).subs(y,lam)-1)==0
 res.append(s.factor((u*Jp+Ls-(1-y)).subs(y,lam)))
 assert s.factor((u*U-(y-2)).subs(y,lam))==0
assert res==[0,0,a-1] and s.factor(Jp-y**2*(y-2)*(a*y-4*y+2*a)/(16*(a-2)))==0
print('cubic-defect coefficients at 1,2,a:',res)
assert [p.subs(y,0),s.factor(p.subs(y,2))]==[0,1]
ta=s.factor(U.subs(y,a)/(subs[-1][1]*P.subs(y,a)))
assert s.factor(ta-a**3*(a-2)**2/(16*(a-1)))==0
F=(y-a)*U;Fp=F.diff(y)
assert [Fp.subs(y,0),Fp.subs(y,2),s.factor(Fp.subs(y,a)-U.subs(y,a))]==[0,0,0]
sa=s.factor(F/U.subs(y,a));sb=s.factor(Jp-p.subs(y,a)*sa)
assert s.factor(sb+y**2*(y-2)*(4*y*y-(5*a+4)*y+6*a)/(16*(a-2)))==0
print('first compensated a read requires a same-clock incoming g read:',ta)
print('third nonzero compensated clock: two original incoming-sum ratios',sb,sa)
ell=113
D=lambda u:132*u**5-330*u**4+300*u**3-120*u**2+20*u-1
roots=[j for j in range(ell) if D(j)%ell==0]
assert roots==[7,21,57,93,107] and 132%ell
h=lambda u,v,w:16*w*w-20*v*w-8*u*w+12*u*v
res=[h(u,v,w)%ell for u,v,w in permutations(roots,3)]
assert len(res)==60 and all(res) and prod(res)%ell==82
print('five distinct interior-node roots mod 113:',roots,'; all 60 ordered-triple factors nonzero; product 82')
# A third primitive is free of corrections at every receiver with g_i=d_i=0.
k=(y-1)*(y-2)*(y-a);Jk=s.integrate(k,y);forms=[p,Fp,k,Jp,F,Jk]
pp=1321;rr=[u for u in range(pp) if D(u)%pp==0]
assert rr==[378,587,661,735,944] and 132%pp!=0
clear=[s.Poly(s.cancel(240*(a-2)*f),y,a,domain=s.ZZ) for f in forms]
def obs(xx,aa,start):
 return tuple(sum(int(c)*pow(xx,i,pp)*pow(aa,j,pp) for (i,j),c in poly.terms())%pp for poly in clear[start:start+3])
def det(u,v,w):
 return (u[0]*(v[1]*w[2]-v[2]*w[1])+u[1]*(v[2]*w[0]-v[0]*w[2])+u[2]*(v[0]*w[1]-v[1]*w[0]))%pp
from itertools import combinations
source=[];target=[]
for u,v in permutations(rr,2):
 norm=lambda w:2*w*pow(u,-1,pp)%pp
 aa=norm(v);assert 240*(aa-2)%pp
 columns=[obs(norm(w),aa,0) for w in [0,*rr]]
 source.extend(det(*w) for w in combinations(columns,3))
 for w in [1,*rr]:
  if w in [u,v]:continue
  b=obs(norm(w),aa,3);target.extend(det(c,d,b) for c,d in combinations(columns,2))
assert len(source)==400 and len(target)==1200 and all(source) and all(target)
print('split prime 1321: 400 independent donor triples, 1200 nonzero two-donor/receiving-clock determinants; products',prod(source)%pp,prod(target)%pp)
