#!/usr/bin/env python3
"""An actual 17-row algebraic DIRK. Six interchangeable real roots are evaluated in Q[X]/H, not numerically."""
from flint import fmpq as Q,fmpq_poly as Poly,fmpq_mat
from pathlib import Path
from math import prod
from itertools import combinations_with_replacement,product
from functools import cache
import json
from collections import Counter
Z=Q(0);one=Q(1);x=Poly([0,1])
H=Poly([301,-7266,54936,-184128,303534,-241164,73788]); z0=Q(0); e=Q(1,2); bt=Q(-1);be=Q(256,2125)
vp=(-Q(105,8)*x*(66*x**4-132*x**3+84*x*x-18*x+1))%H; ve=Q(1075,256); vt=Q(-215,16)
mu=[Q(1,i+1)-bt-be*e**i for i in range(13)]
b0=sum((mu[i]*H[i] for i in range(7)),Z)/H[0]
def U(v):
 v=v%H
 return sum((v[i]*(mu[i]-(b0 if i==0 else Z)) for i in range(6)),Z)
assert all((b0 if i==0 else Z)+U(x**i)+be*e**i+bt==Q(1,i+1)for i in range(13))
assert all(U(x**i*vp)+be*e**i*ve+bt*vt==0 for i in range(7))
assert U(vp*vp)+be*ve**2+bt*vt**2==0
old=json.loads(Path(__file__).resolve().with_name('boole-old.json').read_text())
A=[[Q(q)for q in r] for r in old['A']];DD=[[Q(q)for q in r] for r in old['decoder']]
c=tuple(map(Q,old['c']));d=(1-x)/2;de=(1-e)/2
def dot(u,v):return sum((a*b for a,b in zip(u,v,strict=True)),Z)
def read(v):return b0*v[0][0]+U(v[1])+be*v[2]+bt*v[3]
Wp=lambda k:(tuple(b0*int(j==0)for j in range(9)),(1-x)**k,be*(1-e)**k,bt*int(k==0))
V1=(tuple(one for _ in c),Poly([1]),one,one)
def times(a,b):return tuple(i*j for i,j in zip(a[0],b[0])),a[1]*b[1]%H,a[2]*b[2],a[3]*b[3]
def pt(x,n):
 v=V1
 for j in range(n):v=times(v,x)
 return v
def plus(a,b):return tuple(i+j for i,j in zip(a[0],b[0])),a[1]+b[1],a[2]+b[2],a[3]+b[3]
# Fill the cubic reverse defect on the six roots using all six independent
# polynomial coordinates. Its four copy-band and two bridge moments are zero.
B=x*(x-1)*(x-Q(3,2))*(x-2)
T=[(B*x**k,B(e)*e**k)for k in range(4)]+[(vp,ve),(x*vp,e*ve)]
ge=be*(1-e)**3/6
mat=fmpq_mat([[U((x**k)*u) for k in range(6)]for u,t in T])
coeffs=mat.solve(fmpq_mat([[-ge*t]for u,t in T]))
g=Poly([coeffs[k,0] for k in range(6)])
assert all(U(g*u)+ge*t==0 for u,t in T)
def divide(f,d):
 h,a,b=d.xgcd(H);assert h==1
 return (f*a)%H
ay=1-e;y=1-x
t=divide(g-y**3/6,ay*(ay-y));d= (y/2-divide(ay*t,y))%H
u=(y-t-d)%H;de=ay/2
assert (ay*t+y*d-y*y/2)%H==0 and (ay*ay*t+y*y*d-y**3/3-g)%H==0
F=[x**(k+1)/(k+1)-d*x**k+(vp if k==5 else Z) for k in range(6)]
Fe=[e**(k+1)/(k+1)-de*e**k-U(t*x**k)/be+(ve if k==5 else Z) for k in range(6)]
N=[(U(u*x**k)+be*(1-e)*e**k/2)/bt for k in range(6)]
Ft=[Q(1,k+1)-N[k]+(vt if k==5 else 0) for k in range(6)]
RR=[dot(F,tuple(r[j]for r in DD))%H for j in range(9)]
RE=[dot(Fe,tuple(r[j]for r in DD)) for j in range(9)]
RT=[dot(Ft,tuple(r[j]for r in DD)) for j in range(9)]
def act(v):
 vv,p,f,last=v
 return (tuple(dot(r,vv)for r in A),
   (dot(RR,vv)+d*p)%H,
   dot(RE,vv)+de*f+U(t*p)/be,
   dot(RT,vv)+(U(u*p)+be*(1-e)*f/2)/bt)
clock=act(V1);assert clock==(c,x,e,one)
v=act(pt(clock,5))
assert (v[0][0],v[1]-x**6%H/6,v[2]-e**6/6,v[3]-one/6)==(0,vp,ve,vt)
# Projected adjoint D(1),D(2) may be tested on all 17 independent coordinates by
# the isomorphism of the six split evaluation sites with the quotient-polynomial block.
def weightedY(v,k):
 return b0*v[0][0]+U(v[1]*(1-x)**k)+be*v[2]*(1-e)**k+bt*v[3]*int(k==0)
cols=[(tuple(Q(int(i==j)) for j in range(9)),Poly(),Z,Z)for i in range(9)]+[((Z,)*9,x**i,Z,Z)for i in range(6)]+[((Z,)*9,Poly(),one,Z),((Z,)*9,Poly(),Z,one)]
for col in cols:
 for k in (0,1):assert weightedY(act(col),k)==weightedY(col,k+1)/(k+1)
@cache
def parts(n,m=1):
 if not n:return [()]
 return [(k,*r)for k in range(m,n+1)for r in parts(n-k,k)]
def main():
 T=[[]];tap=[];gamma=[];first=None
 print('17 physical rows = 9 old + 6 Radau roots + exceptional 1/2 + terminal 1.')
 print('Six exact cubic reverse-defect annihilations paid on the six Radau clocks.')
 print('true clocks, two weighted adjoints, grade-six bush defect profile, 7 moments and square all verified.')
 print('b_0=',b0,'b_e=',be,'b_t=',bt)
 for n in range(1,14):
  T.append([]);bad=0
  for pa in parts(n-1):
   S=[combinations_with_replacement(T[j],pa.count(j))for j in sorted(set(pa))]
   for pr in product(*S):
    t=tuple(i for r in pr for i in r);g=n*prod(gamma[j] for j in t);v=V1
    for j in t:v=times(v,tap[j])
    err=g*read(v)-1
    if err:
     bad+=1
     if first is None:first=n,t,str(err)
    T[n].append(len(gamma));gamma.append(g);tap.append(act(v) if n<13 else None)
  print('grade',n,'trees',len(T[n]),'pass',len(T[n])-bad,'fail',bad,flush=True)
 print('first genuine failure (grade, child catalog indices, normalized error):',first)
if __name__=='__main__':main()
