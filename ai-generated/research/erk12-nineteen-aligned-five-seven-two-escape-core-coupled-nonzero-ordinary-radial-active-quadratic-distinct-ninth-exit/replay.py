#!/usr/bin/env python3
# Exact projection and good-place exhaustion of the original stage-ten equations.

from sympy import Poly, QQ, cancel, fraction, resultant, symbols, factor
X,t,r=symbols('X t r')
D5=132*X**5-330*X**4+300*X**3-120*X**2+20*X-1
A=D5.subs(X,2*t); B=D5.subs(X,t)
K=264*t**5
HQ=528*t**4-528*t**3+180*t*t-24*t+1
h2=-12*(4752*t**5-5720*t**4+2400*t**3-480*t**2+40*t-1)
J=1/(K*r); xi=(2-r-40*t*HQ*r)/(2*(2-r));e=2+J*xi
alpha=(8*K*(e+r)-h2)/A
D=(-3*X**2+(-9+alpha)*X+(4+16*B/A-alpha))
gamma=20-8*e+3*J; aa=-8*K/A
P=Poly(4*D-gamma*aa*(X-1)*(X-r),X)
le,ls,lp=P.nth(2),P.nth(1),P.nth(0)
Cr=J*(112*xi**2-90*xi+18)+18-44*xi
Lr=J*(15-36*xi)+12
def fn(f): return fraction(cancel(f))[0]
F1,F2=map(fn,(-ls-2*le-xi*lp,Cr*lp+Lr*le))

from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx
from itertools import permutations
from functools import reduce
assert [Poly(f,r,t).degree_list()for f in (F1,F2)]==[(2,10),(5,15)]
rr=Poly(resultant(F1,F2,r),t,domain=QQ)
assert rr.degree()==60
Qc=rr.exquo(Poly(t**8*HQ**6,t,domain=QQ)).primitive()[1].clear_denoms(convert=True)[1]
assert Qc.degree()==28
C127=fmpz_mod_poly_ctx(127)
bc=C127([int(Qc.nth(i))for i in range(29)])
assert bc.degree()==28 and bc.is_irreducible()

G1,G2,G3=map(fn,(gamma,(-9+alpha)-3*e,(4+16*B/A-alpha)+3*J))
rs=[Poly(resultant(G1,G,r),t,domain=QQ)for G in (G2,G3)]
assert [q.degree()for q in rs]==[30,30]
assert rs[0].gcd(rs[1]).monic()==Poly(t**11*HQ/528,t,domain=QQ)
print('Active quadratic distinct receivers: exact degree-60 projection leaves one irreducible degree-28 field; reused harmonic labels fail.')

p=29;t0=28
C=fmpz_mod_poly_ctx(p); zt=C.gen()
def spec(f):
 pol=Poly(f,t)
 return C([int(pol.nth(i)) for i in range(pol.degree()+1)])(t0)
bar=C([int(Qc.nth(i))for i in range(29)])
assert bar.degree()==28 and bar(t0)==0 and bar.derivative()(t0)!=0
assert t0!=0 and spec(HQ)!=0 and spec(A)!=0
F1bar=C([spec(Poly(F1,r).nth(i))for i in range(3)])
F2bar=C([spec(Poly(F2,r).nth(i))for i in range(6)])
assert F1bar.degree()==2
rbar=F2bar%F1bar
assert rbar.degree()==1
r0=int(-rbar[0]/rbar[1])
assert r0==28 and r0 not in (0,2) and F1bar(r0)==F2bar(r0)==0

F=fq_default_ctx(p,1,var='u');Z=fq_default_poly_ctx(F);X=Z.gen();zero=Z(0)
tt=F(t0); rt=F(r0); k=264*tt**5
aa=F(int(spec(A)));bb0=F(int(spec(B))); h2b=F(int(spec(h2)))
j=1/(k*rt)
xi0=(2-rt-40*tt*F(int(spec(HQ)))*rt)/(2*(2-rt))
e=2+j*xi0
al=(8*k*(e+rt)-h2b)/aa
DD=-3*X**2+(-9+al)*X+4+16*bb0/aa-al
g0=20-8*e+3*j; al0=-8*k/aa
Q= X**2-e*X+j
TT=4*DD-g0*al0*(X-1)*(X-rt)
assert TT.degree()==2 and Q(2)!=0
SL=[q for q,m in Q.roots() if m==1]
YZ=[q for q,m in TT.roots() if m==1]
assert sorted(map(int,SL))==[4,17] and sorted(map(int,YZ))==[25,27]
assert TT.gcd(DD).degree()==0
assert len(set(map(int,[F(0),F(1),F(2),*SL,*YZ])))==7
d5=lambda x:132*x**5-330*x**4+300*x**3-120*x**2+20*x-1
NN,rem=divmod(-16*X*d5(tt*X)/aa+X**4*(3*X**2-15*X+20),X-2)
assert rem==0
print('Active quadratic distinct receivers: full-degree simple place above 29 recovers both ordered harmonic and receiver pairs.')
def f(x):return x*x*(2-x)
def wh(x):return x*x*(x-1)*(3*x-7)/3
def W(x,V):return (-x**3*(3*x*x-15*x+20)+(14-3*x*x-3*x)*V)/12
def bb(x,v):return [x,x*x,x**3,v,x**4+(x-1)*v/5]
def gg(x,v):return [(x*x-v)/2,(x**3-v)/3,(x**4+(x-2)*v)/4,(1-x)*v,(x**5+v*(x*x+x-3))/5]
dot=lambda a,b:sum((x*y for x,y in zip(a,b)),zero)
def old(S,L):
 a1=F(1);a2=F(2);n=F(-4)
 nodes=[(a1,a1),(a2,n),(a2,F(0)),(S,f(S)),(L,f(L))]
 ww=[F(0),F(0),-F(4)/3,wh(S),wh(L)]
 V=[bb(*r) for r in nodes]
 M=[[a[i] for a in V]+[F(i==j)for j in range(5)]for i in range(5)]
 for i in range(5):
  k=next(k for k in range(i,5)if M[k][i]!=0); M[i],M[k]=M[k],M[i]
  us=M[i][i]; M[i]=[a/us for a in M[i]]
  for k in range(5):
   if k!=i:M[k]=[a-M[k][i]*b for a,b in zip(M[k],M[i])]
 M=[r[5:]for r in M]
 fit=lambda L:[sum((L[i]*M[i][j]for i in range(5)),F(0))for j in range(5)]
 drv=fit([(a-1)*b for a,b in nodes])
 assert dot(drv,gg(X,X))==W(X,X) and dot(drv,gg(X,X**2))==W(X,X**2)
 Dt=lambda x,v:(x-1)*v-dot(drv,bb(x,v))
 L0=[F(-1),F(3),F(0)]
 tt=[lambda x,v:x**5,lambda x,v:x*x*v,W]
 ss=[lambda x:x**6/6,lambda x:0*x,lambda x:0*x]
 Fs=[fit([a**5 for a,b in nodes]),fit([a*a*b for a,b in nodes]),fit(ww)]
 nodes=[nodes[i] for i in (0,1,3,4)];ww=[ww[i] for i in (0,1,3,4)]
 def interp(xs,ys):
  y=zero
  for a,b in zip(xs,ys):
   z=Z(b)
   for u in xs:
    if u!=a:z=z*(X-u)/(a-u)
   y+=z
  return y
 a,b,c=(X for i in range(3))
 Gs=interp([a for a,v in nodes],[(a-2)*w/v for (a,v),w in zip(nodes,ww)])
 K0=(X-2)*W(X,F(0));K1=(X-2)*(W(X,F(1))-W(X,F(0)))-Gs
 AA=[]; BB=[]; EE=[]; FF=[]
 for i in range(3):
  fi=Fs[i]
  PL=interp([a for a,v in nodes],[(dot(fi,gg(a,v))[0]-ss[i](a)-L0[i]*w)/v for (a,v),w in zip(nodes,ww)])
  base=lambda v:dot(fi,gg(X,v))-ss[i](X)-L0[i]*W(X,v)-v*PL
  fbase=lambda v:tt[i](X,v)-dot(fi,bb(X,v))-L0[i]*Dt(X,v)
  A=base(F(0));B=base(F(1))-A;E=fbase(F(0));G=fbase(F(1))-E
  AA.append(A);BB.append(B);EE.append(E);FF.append(G)
 e=EE[0]+f(X)*FF[0]
 assert e==X*(X-1)*(X-2)*(X-S)*(X-L)
 assert EE[1]+f(X)*FF[1]==-e and EE[2]+f(X)*FF[2]==0
 assert EE[0](0)+EE[1](0)==0 and FF[0](0)+FF[1](0)==2
 return K0,K1,AA,BB,EE,FF

def det(m):
 return sum(((-1)**sum(p[i]>p[j]for i in range(len(p))for j in range(i+1,len(p))) *
  reduce(lambda a,b:a*b,(m[i][j]for i,j in enumerate(p)),Z(1))
             for p in permutations(range(len(m)))),zero)

def reduce_rows(rows):
 n=0
 for i in range(3):
  indices=[l for l in range(n,4) if rows[l][i]!=0]
  if not indices:continue
  l=indices[0];rows[l],rows[n]=rows[n],rows[l]
  u=rows[n][i];rows[n]=[q/u for q in rows[n]]
  for h in range(4):
   if h!=n:
    q=rows[h][i];rows[h]=[a-q*b for a,b in zip(rows[h],rows[n])]
  n+=1
 return n,rows

u=7*e-3*j-16;assert u!=0
RR=f(X)+2*X*(X-1)*(X-2-u)/u
sq=6*Q(2)*X/u
W0=W(X,F(0));WV=W(X,F(1))-W0
for S,L in permutations(SL):
 K0,K1,AA,BB,EE,FF=old(S,L)
 for y,z in permutations(YZ):
  vy,vz=NN(y)/DD(y),NN(z)/DD(z)
  yD,zD=[5*(q-2)*(v-f(q))/4 for q,v in zip((y,z),(vy,vz))]
  assert yD!=0 and zD!=0
  ky=K0(y)+vy*K1(y);kz=K0(z)+vz*K1(z)
  assert ky!=0 and kz!=0
  li=[(a(y)+vy*b(y))/ky for a,b in zip(AA,BB)]
  assert all(a(z)+vz*b(z)==l*kz for a,b,l in zip(AA,BB,li))
  mat=[]
  for a,b,e0,f0,l in zip(AA,BB,EE,FF,li):
   mat.append([b-l*K1,e0(y)+f0(y)*vy-l*(X-2)*yD,e0(z)+f0(z)*vz-l*(X-2)*zD,a-l*K0])
  mat.append([(X-2)*DD,12*X*yD,12*X*zD,-(X-2)*NN])
  D10=det(mat)
  cut=X*(X-1)*(X-2)**2*(X-S)*(X-L)*(X-y)*(X-z)
  residual,erm=divmod(D10,cut)
  assert erm==0 and D10.degree()==10 and residual.degree()==2
  assert residual.monic()==X**2+3*X+22 and residual.is_irreducible()
  for q,v0 in [(F(0),F(0)),(F(1),F(1)),(S,f(S)),(L,f(L)),(y,vy),(z,vz)]:
   rank,matq=reduce_rows([[P(q) for P in row]for row in mat])
   assert rank==3 and matq[3][3]==0
   assert [-matq[i][3]for i in range(3)]==[v0,F(0),F(0)]
  E=fq_default_ctx(p,2,var='q');Z2=fq_default_poly_ctx(E)
  lift=lambda PP:Z2([E(int(PP[i]))for i in range(PP.degree()+1)])
  roots=[q for q,m in lift(residual).roots()if m==1]
  assert len(roots)==2
  for x in roots:
   rank,mx=reduce_rows([[lift(P)(x)for P in row]for row in mat])
   assert rank==3 and mx[3][3]==0
   v,T1,T2=[-mx[i][3]for i in range(3)]
   WB=lift(W0)(x)+lift(WV)(x)*v+T1*E(int(yD))+T2*E(int(zD))
   assert v*v-v*lift(RR)(x)-lift(sq)(x)*WB!=0
print('Active quadratic distinct receivers: every old stage-ten rank is three, and both genuine residual roots violate the original square in all four assignments.')
