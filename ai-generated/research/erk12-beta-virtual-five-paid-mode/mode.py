"""Exact real cubic shared paid size-six mode and a nonterminal adjoint ingress."""
from pathlib import Path
import sys
root=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(root/'erk12-beta-virtual-five-three-family-ten'))
from gate import Q,ev,nod,pw,dot,sol,T,l1,pp,polyfit,mul,add,interp,I,sign
from literal10 import V6,TT,qqtree,qt,pad,tr,H,size,fe,fe4,fe5
import algebraic as alg
from algebraic import F,FP,FQ
from head import solve,basis
import sympy as s

E=Q(1,2); X0=Q(3,20); QE=Q(64,525)
CP=[8232,-39995,22136,32212]
HP=list(map(Q,[0,'1/66','-3/11','14/11',-2,1]))
Z0=list(map(Q,['1/12','21/50','67/100','18/25','217/500','4/5']))
END=Q(19,20)
def interval_root():
 a,b=Q(255,1000),Q(256,1000)
 assert ev(CP,a)*ev(CP,b)<0
 assert ev([i*v for i,v in enumerate(CP)if i],I(a,b)).sign()
 f=ev(CP,a)
 for _ in range(180):
  h=(a+b)/2;r=ev(CP,h)
  assert r
  if f*r>0:a=h
  else:b=h
 return I(a,b)
def field():
 X=s.Symbol('X')
 P=s.Poly(sum(v*X**j for j,v in enumerate(CP)),X)
 assert P.is_irreducible
 alg.MOD=FP([FQ(v,CP[-1])for v in CP])
 y=F(FP([0,1]));assert ev(CP,y)==0
 return y

def scalar(y,C,end=None,z=None):
 z=[C(t)for t in Z0] if z is None else list(z)
 tau=C(END) if end is None else end
 ps=lambda f:l1(f)-QE*ev(f,C(E))
 raw=[C(0),y]+z+[tau]
 N9=nod(raw);mu=ps(N9)
 b=ps([0]+N9)/mu
 cs=raw[:-1]+[b,tau]
 clock=[C(0),C(E)]+cs[1:]
 n=len(cs)
 p=[ps(nod(cs[:i]+cs[i+1:]))/pp(cs[:i]+cs[i+1:],x)for i,x in enumerate(cs)]
 pp0=[p[0],C(QE)]+p[1:]
 assert len(clock)==len(pp0)==11
 return clock,pp0,mu

def rect(M,b,rank,C,exact):
 # A fixed pivot column section chosen by nonzero rational/algebraic,
 # or outward interval signs in the oriented replay.
 K=len(M[0]); cast=I.box if C is I else C; A=[[cast(t)for t in v]+[cast(r)]for v,r in zip(M,b,strict=True)]
 piv=[];level=0
 for j in range(K):
  i=next((i for i in range(level,len(A))if sign(A[i][j])),None)
  if i is None:continue
  A[level],A[i]=A[i],A[level]
  q=A[level][j];A[level]=[v/q for v in A[level]]
  for k in range(level+1,len(A)):
   q=A[k][j];A[k]=[a-q*b for a,b in zip(A[k],A[level],strict=True)]
  piv.append(j);level+=1
  if level==rank:break
 assert level==rank
 ret=[C(0)]*K
 for i in range(rank-1,-1,-1):
  j=piv[i];ret[j]=A[i][-1]-sum(A[i][g]*ret[g]for g in piv[i+1:])
 if exact:assert all(dot(r,ret)==a for r,a in zip(M,b,strict=True))
 return ret

def shape(A,T):
 from math import prod
 F={};P={}
 for t in T:
  n=size(t)
  F[t]=[prod(P[u][i]for u in t)for i in range(len(A))]
  P[t]=[n*sum(a*F[t][j]for j,a in enumerate(row))for row in A]
 return F

def baseline(y,C,exact=True,end=None,z=None):
 e,x=C(E),C(X0)
 T4=[t for t in TT if size(t)<=4]
 A=[[]]+[[qt(E)*qt(k)for k in row]for row in fe]
 L=[qt(E)*qt(v)for v in fe4];B=[qt(E)*qt(v)for v in fe5]
 for i,t in enumerate((0,-1,2)):
  A.append([l+t*(b-l)for l,b in zip(L,B,strict=True)]+[H.zero]*i)
 FF=qqtree(A,TT,H)
 A.append(solve([FF[t]for t in T4],[qt(X0)**size(t)/size(t)for t in T4],H))
 early=qqtree(A,TT,H)
 A=[[C(str(q))for q in row]for row in A]
 FF={t:[C(str(u))for u in v]for t,v in early.items()}
 eta={t:(sum(a*FF[t][j]for j,a in enumerate(A[-1]))-x**size(t)/size(t))/ev(HP,x) for t in TT}
 if exact:assert all(not eta[t]for t in T4) and any(eta.values())
 prefix=list(FF.values())
 A.append(rect(prefix,[y**size(t)/size(t)+eta[t]*ev(HP,y)for t in TT],8,C,exact))
 # Use actual polynomial receiver functions on the full prefix11.
 F6=shape(A,TT)
 coeff=[rect([F6[t]for t in TT],[C(int(size(t)==j))/j+eta[t]*HP[j]for t in TT],9,C,exact)
               for j in range(1,6)]
 raw=lambda c:[sum(w*pw(c,j)for j,w in enumerate(col,1))for col in zip(*coeff,strict=True)]
 diff=[a-b for a,b in zip(pad(A[-1],11),raw(y),strict=True)]
 cp,ps,mu=scalar(y,C,end=end,z=z)
 for v in cp[3:]:
  A.append(pad([a+b*v/y for a,b in zip(raw(v),diff,strict=True)],len(A)))
 c=[sum(row,C(0))for row in A[:9]]+[x]+cp[2:]
 p=[ps[0]]+[C(0)]*5+[ps[1],-ps[1]/3,ps[1]/3,C(0)]+ps[2:]
 th=[C(0)]*6+list(map(C,[Q(-1,2),Q(1,3),Q(1,6)]))+[C(0)]*10
 hv=[C(0)]*9+[ev(HP,v)for v in c[9:]]
 if exact:
  assert [sum(row,C(0))for row in A]==c
  assert all(dot(p,[v**j for v in c])==Q(1,(j+1)*(j+2))for j in range(11))
  assert all(not dot(p,[a*v**j for a,v in zip(hv,c,strict=True)])for j in range(6))
  assert not dot(p,[h*h for h in hv])
  assert all(p[i]for i in [0,6,7,8]+list(range(10,19)))
  assert all(hv[i]for i in range(9,19))
  assert not any(tr(A,th))
 return A,p,c,hv,th,eta

def exact_ranks(A,C):
 F0=shape(A,V6)
 rows=[F0[t]for t in V6]
 def rank(M):return len(basis(M,[C(0)]*len(M),type('Field',(),{'zero':C(0),'one':C(1)})()))
 assert [rank([row[:i]for row in rows])for i in (9,10,11,12,13,14,19)]==[8,9,10,11,12,13,13]
 L=[[row[i]for row in rows]for i in range(19)]
 return F0,L

def carrier(c,p,C):
 # The scalar domain is raw {origin,x,all later ordinary}; e is a
 # genuine isolated constant unit and therefore not a carrier site.
 ix=[0]+list(range(9,19))
 raw=[c[i]for i in ix]
 rho=[C(1)/pp(raw[:i]+raw[i+1:],v)for i,v in enumerate(raw)]
 k=-p[-1]*T(0,c[-1])/rho[-1]
 R=[C(0)]*19
 for i,v in zip(ix,rho,strict=True):R[i]=k*v
 return R

def shifted8(y,C,exact=True):
 A,p,c,hv,th,Hh=baseline(y,C,exact)
 old=[list(row)for row in A]
 R=carrier(c,p,C)
 t,b=c[-1],c[-2]
 q0=[u*T(0,x)+r for u,x,r in zip(p,c,R,strict=True)]
 L=interp(t,b,-p[-1]*T(1,t)/R[-1],(t*q0[-2]-p[-2]*T(1,b))/R[-2])
 q1=[u*T(1,x)+r*ev(L,x)for u,x,r in zip(p,c,R,strict=True)]
 W=[p,[u*v for u,v in zip(p,c,strict=True)],R]
 Out=[q0,q1,[C(0)]*19]
 F0=shape(A,V6)
 dif=[[z-x for z,x in zip(q,tr(A,p0),strict=True)]for q,p0 in zip(Out[:2],W[:2],strict=True)]
 for j in range(19):
  pos=list(range(max(j+1,17),19))
  if not pos:
   if exact:assert all(v[j]==0 for v in dif)
   continue
  n=len(pos)
  x=sol([[p0[i]for i in pos]for p0 in W[:n]],[v[j]for v in dif[:n]])
  if exact:assert all(dot([p0[i]for i in pos],x)==v[j]for p0,v in zip(W[:2],dif,strict=True))
  for i,q in zip(pos,x,strict=True):A[i][j]+=q
 # Only the actual shifted grade-six carrier row is imposed here.
 M=[F0[t][:16]for t in V6]
 d=rect(M,[-dot(tr(A,R),F0[t])for t in V6],13,C,exact)
 MM=[[u[i]for i in (16,17,18)]for u in W]
 for j,x in enumerate(d):
  u=sol(MM,[C(0),C(0),x])
  for i,t in enumerate(u,16):A[i][j]+=t
 if exact:
  assert [tr(A,w)for w in W[:2]]==Out[:2]
  assert all(not dot(tr(A,R),F0[t])for t in V6)
  assert all(sum((u-v)*F0[t][j]for j,(u,v)in enumerate(zip(A[i],old[i],strict=True)))==0
                     for i in range(19)for t in TT)
  assert [sum(u,C(0))for u in A]==c
  assert not any(tr(A,th))
 if exact:exact_ranks(A,C)
 defect=6*dot(tr(A,[p0*x*x for p0,x in zip(p,c,strict=True)]),[x**5 for x in c])-C(Q(1,90))
 return A,p,c,hv,th,R,L,defect

if __name__=='__main__':
 y=field();A,p,c,hv,th,R,L,d=shifted8(y,F)
 assert d
 print('Exact cubic literal: four through-five primitive grades nominal; real H mode with all linear moments and square;')
 print('pA, pCA and actual grade-six S A; exact nonzero size-nine unit.')
 y=interval_root()
 A,p,c,hv,th,R,L,d=shifted8(y,I,False)
 assert d.sign() and all((a-b).sign()for i,a in enumerate([c[0],I(E)]+c[9:])for b in ([c[0],I(E)]+c[9:])[i+1:])
 assert all(p[i].sign()for i in [0,6,7,8]+list(range(10,19)))
 assert all(hv[i].sign()for i in range(9,19))
 assert A[10][9].sign()
 print('Guarded clocks y, penultimate, terminal:',c[10].show(),c[-2].show(),c[-1].show())
 print('Literal first live read A[y,x]=',A[10][9].show(),'; nonflat size-nine defect',d.show())
