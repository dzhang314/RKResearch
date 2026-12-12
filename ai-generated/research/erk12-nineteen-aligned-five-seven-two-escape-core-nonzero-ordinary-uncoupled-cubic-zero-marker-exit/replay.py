#!/usr/bin/env python3
# Uncoupled cubic with nonzero ordinary image and zero terminal marker.
import sympy as sp
S,x,r=sp.symbols("S x r")
Q=sp.Rational
sig=[1,2,2,S,S]
f=lambda x:x*x*(2-x)
V=[1,-4,0,f(S),0]
T=3*S*S-15*S+20
W=[0,0,-Q(4,3),S*S*(S-1)*(3*S-7)/3,-S**3*T/12]
base=lambda x,v:sp.Matrix([x,x*x,x**3,v,x**4+Q(1,5)*(x-1)*v])
rhs=lambda x,v:sp.Matrix([Q(1,2)*(x*x-v),Q(1,3)*(x**3-v),Q(1,4)*(x**4+(x-2)*v),(1-x)*v,Q(1,5)*(x**5+v*(x*x+x-3))])
M=sp.Matrix.hstack(*(base(a,b)for a,b in zip(sig,V)));Mi=M.inv()
wc=sp.Matrix([[(a-1)*b for a,b in zip(sig,V)]])*Mi
Wb=lambda a,b:sp.factor((wc*rhs(a,b))[0])
R=x*((S-4)*x*x+6*x-2*S)/(2-S)
Rr=R.subs(x,r);P=sp.cancel(R/x);U=(x-1)*(x-2)*(x-S)
raw=[sp.S.One,sp.Integer(2),S]
def lag(zs,vs):return sp.factor(sum(v*sp.prod((x-b)/(a-b)for b in zs if b!=a)for a,v in zip(zs,vs)))
D=[];E=[];Dclean=[];wdev=sp.factor((r-1)*Rr-(wc*base(r,Rr))[0])
for F,fr,model in [([a**5 for a in sig],r**5,x**6/6),([a*a*b for a,b in zip(sig,V)],r*r*Rr,sp.S.Zero),(W,Wb(r,Rr),sp.S.Zero)]:
 c=sp.Matrix([F])*Mi
 adv=lambda a,b:sp.factor((c*rhs(a,b))[0])
 L2=(adv(2,0)-model.subs(x,2))/W[2];LS=(adv(S,0)-model.subs(x,S))/W[4]
 L=sp.factor(((S-x)*L2+(x-2)*LS)/(S-2))
 Dclean.append(sp.factor(adv(x,0)-model-Wb(x,0)*L))
 G=sp.factor(adv(x,R)-model-Wb(x,R)*L)
 PF=lag(raw,[sp.cancel(G.subs(x,a)/R.subs(x,a))for a in raw])
 D0=sp.factor((G-R*PF)/(x*U))
 A=sp.factor((D0*P.subs(x,r)-D0.subs(x,r)*P)/((x-r)*P.subs(x,r)))
 B=sp.factor(fr-(c*base(r,Rr))[0]-wdev*L)
 D.append(A);E.append(B)



from itertools import combinations,permutations
from math import prod
g0=r*(r-1)*(r-2)*(r-S)
guards=((0,S*T),(1,T),(2,1),(S,S*(S*S-6*S+10)*T),(r,S*(S-1)*(S*S-6*S+10)*T))
for clock,known in guards:
 gates=[]
 for ff in E:
  value=sp.cancel(ff.subs(x,clock)/g0)
  n,d=value.as_numer_denom()
  assert sp.cancel((S*(S-1)*(S-2)*T)**12/d).is_polynomial(S,r)
  gates.append(n)
 assert all(sp.degree(v,r)<=1 for v in gates)
 g=sp.gcd_list([sp.resultant(gates[i],gates[j],r)for i,j in combinations(range(3),2)])
 assert g!=0 and sp.cancel(g/known).is_Rational
assert sp.discriminant(T,S)<0 and sp.discriminant(S*S-6*S+10,S)<0
print('Original zero-origin repeat guards: all five added donor columns are nonzero under the actual old-label hypotheses.',flush=True)

p=1609
assert all(p%d for d in range(2,41))
D5=lambda x:(132*x**5-330*x**4+300*x**3-120*x*x+20*x-1)%p
roots=[x for x in range(p)if D5(x)==0]
assert roots==[256,464,805,1146,1354] and 132%p!=0
FQ=lambda S,r:((3*S*S-4*S-8)*r*r+(-9*S**3+29*S*S-28*S+20)*r+18*S**3-66*S*S+60*S)%p
trips=[FQ(2*b*pow(a,-1,p)%p,2*c*pow(a,-1,p)%p)for a,b,c in permutations(roots,3)]
assert len(trips)==60 and prod(trips)%p==1507
assign=[(prod(a-w for w in rr)+4*prod((a*pow(2,-1,p)%p)-w for w in rr))%p
        for rr in combinations(roots,3) for a in roots if a not in rr]
assert len(assign)==20 and prod(assign)%p==857
print('Split-prime gates: 60 exact fixed echo triples and 20 exact fixed-cubic first-five assignments impossible.',flush=True)
