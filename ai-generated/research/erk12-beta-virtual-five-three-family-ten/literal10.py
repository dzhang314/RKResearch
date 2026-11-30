"""Strict physical assembly for the shorter virtual-order-five head."""
from gate import *
from math import prod as product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'erk12-beta-virtual-five-first-dead'))
from head import catalog,size,tree as qqtree,basis,solve,fe,fe4,fe5,H
import sympy as s
TT=catalog(5)
V6=catalog(6)
E0=Q(11,20);X0=Q(3,20);Y0=Q(27,100)
Z1=Q(1,12);Z2=Q(21,50);Z3=Q(67,100)

def qt(x):return H.convert(s.Rational(x))
def pad(v,n):return list(v)+[0]*(n-len(v))
def tr(A,w):return [sum(w[i]*A[i][j]for i in range(j+1,len(A)))for j in range(len(A))]
def wd(p,c,j):return [u*pw(v,j)for u,v in zip(p,c,strict=True)]
def virt(w,C):
 c=[qt(E0),qt(X0),qt(Y0)]
 return [w[0]]+[C(0)]*5+[w[1],-w[1]/3,w[1]/3]+[C(0),w[2]]+w[3:]
def shape(A,T0):
 F={};K={}
 for t in T0:
  n=size(t)
  F[t]=[product(K[u][i]for u in t)for i in range(len(A))]
  K[t]=[n*sum(q*F[t][j]for j,q in enumerate(row))for row in A]
 return F

def base0():
 e,x,y=map(qt,(E0,X0,Y0))
 A=[[]]+[[e*qt(a)for a in row]for row in fe]
 B=[e*qt(a)for a in fe5]
 L=[e*qt(a)for a in fe4]
 for i,t in enumerate((0,-1,2)):
  A.append([u+t*(v-u)for u,v in zip(L,B,strict=True)]+[H.zero]*i)
 D=qqtree(A,TT,H)
 T4=[t for t in TT if size(t)<=4]
 assert all(sum(a*b for a,b in zip(B,D[t]))==e**size(t)/size(t)for t in TT)
 assert all(sum(a*b for a,b in zip(L,D[t]))==e**size(t)/size(t)for t in T4)
 A.append(solve([D[t]for t in T4],[x**size(t)/size(t)for t in T4],H))
 D=qqtree(A,TT,H)
 assert y==x+x*(x-e)/(2*(2*x-e))
 A.append(solve([D[t]for t in TT],[y**size(t)/size(t)for t in TT],H))
 assert A[-1][-1]==qt(Q(11907,62500))
 D=qqtree(A,TT,H)
 S=[D[t]for t in TT]
 assert len(basis(S,[H.zero]*len(S),H))==9
 coef=[solve(S,[H.one/j if size(t)==j else H.zero for t in TT],H)for j in range(1,6)]
 def raw(c):return [sum(u*c**j for j,u in enumerate(row,1))for row in zip(*coef)]
 eb=[u-v for u,v in zip(pad(B,11),raw(e),strict=True)]
 yb=[u-v for u,v in zip(pad(A[-1],11),raw(y),strict=True)]
 def poly(c):
  return [u+v*c*(c-y)/(e*(e-y))+w*c*(c-e)/(y*(y-e))for u,v,w in zip(raw(c),eb,yb,strict=True)]
 assert poly(e)==pad(B,11) and poly(y)==pad(A[-1],11)
 return A,coef,eb,yb,poly

def ranks():
 A,_,_,_,poly=base0()
 for c in map(qt,[Z1,Z2,Z3]):
  A.append(pad(poly(c),len(A)))
 F=qqtree(A,V6,H)
 M=s.Matrix([F[t]for t in V6])
 N=s.Matrix([[int(k+1==size(t))for k in range(6)]for t in V6])
 assert [M[:,:i].rank()for i in [9,11,12,13,14]]==[8,10,11,12,13]
 assert M[:,:11].row_join(N).rank()==13
 assert M.row_join(N).rank()==13
 # Nominal polynomial on the single unseen grade-six raw state.
 L=M[:,:13].T.nullspace()
 f=nod(list(map(qt,[0,E0,Y0,Z1,Z2])))
 assert s.Matrix.hstack(*[N.T*v for v in L]).rank()==1
 assert all((N.T*v)[i]==(N.T*v)[-1]*f[i]for v in L for i in range(6))
 print('Exact grade-six ranks 8/10/11/12/13 and one missing true f5 at physical donor 14.')
 return [[Q(str(F[t][i]))for i in range(13)]for t in V6]

def rect(M,b,C,exact):
 # The left data are rational. Select the exact donor pivot section;
 # consistency of all other equations is independently proved/checked.
 P={};n=len(M[0])
 for a,v in zip(M,b,strict=True):
  w=list(a)
  for j in range(n):
   q=w[j]
   if not q:continue
   if j not in P:
    P[j]=([g/q for g in w],v/C(q));break
   h,r=P[j]
   w=[u-q*t for u,t in zip(w,h,strict=True)];v-=C(q)*r
  else:
   if exact:assert v==0
 assert len(P)==12
 x=[C(0)]*n
 for j in sorted(P,reverse=True):
  a,rhs=P[j]
  x[j]=rhs-sum(C(a[i])*x[i]for i in range(j+1,n))
 if exact:assert all(sum(C(u)*v for u,v in zip(row,x,strict=True))==b for row,b in zip(M,b,strict=True))
 return x

def build(d,k,C,exact=True,rnk=None):
 if rnk is None:rnk=ranks()
 G=gate(d,k,details=True)
 if exact:assert all(v==0 for v in G['g'])
 A,coeff,eB,yB,_=base0();A=[[C(str(q))for q in row]for row in A]
 ep,yp=C(E0),C(Y0)
 coeff=[[C(str(v))for v in row]for row in coeff]
 eB,yB=[C(str(q))for q in eB],[C(str(q))for q in yB]
 for u in G['c'][3:]:
  nn=[sum(v*pw(u,j)for j,v in enumerate(g,1))for g in zip(*coeff,strict=True)]
  A.append(pad([q+v*u*(u-yp)/(ep*(ep-yp))+w*u*(u-ep)/(yp*(yp-ep))
          for q,v,w in zip(nn,eB,yB,strict=True)],len(A)))
 assert len(A)==19
 c=[sum(row,C(0)) for row in A[:9]]+[C(X0),C(Y0)]+G['c'][3:]
 p=virt(G['p'],C)
 R=virt([u*v for u,v in zip(G['p'],G['r'],strict=True)],C)
 th=[C(0)]*6+[C(Q(-1,2)),C(Q(1,3)),C(Q(1,6))]+[C(0)]*10
 # The theta weights at t=(0,-1,2) are (-1/2,1/3,1/6).
 F=shape(A,V6)
 pC,pC2,pC3=(wd(p,c,j)for j in range(1,4))
 RC=wd(R,c,1)
 W=[p,pC,pC2,R,pC3,RC]
 Out=[[p[i]*T(j,c[i])+(0 if j==0 else R[i] if j==1 else R[i]*ev(G['U'],c[i]))
      for i in range(19)]for j in range(3)]
 Out.append([R[i]*ev(G['P'],c[i])for i in range(19)])
 Out.append([p[i]*T(3,c[i])for i in range(19)])
 Out.append([C(0)]*19)
 # Use the last four receivers for the four full vector equations.
 dif=[[a-b for a,b in zip(D,tr(A,w),strict=True)]for D,w in zip(Out[:4],W[:4],strict=True)]
 old=[list(row)for row in A]
 for j in range(19):
  pos=list(range(max(j+1,15),19))
  n=len(pos)
  if not n:
   if exact:assert all(row[j]==0 for row in dif)
   continue
  Z=[[w[i]for i in pos]for w in W[:n]]
  v=sol(Z,[a[j]for a in dif[:n]])
  if exact:assert all(dot([w[i]for i in pos],v)==a[j]for w,a in zip(W[:4],dif,strict=True))
  for i,b in zip(pos,v,strict=True):A[i][j]+=b
 if exact:
  assert [tr(A,w)for w in W[:4]]==Out[:4]
  assert all(sum((u-v)*F[t][j]for j,(u,v)in enumerate(zip(A[i],old[i],strict=True)))==0
                   for i in range(19)for t in TT)
 # Repair the one late donor, then land the two V6 corrections on first13.
 tau=G['dif'][0]/(G['WX'][0]*G['vv'][0])
 for i,u in zip(range(14,19),[C(1)]+G['nu'],strict=True):A[i][13]+=tau*p[13]*u/p[i]
 M=[[w[i]for i in range(13,19)]for w in W]
 def res(j):
  Z=[a-b for a,b in zip(Out[j],tr(A,W[j]),strict=True)]
  return [dot(Z,F[t])for t in V6]
 da,db=[rect(rnk,res(j),C,exact)for j in (4,5)]
 vary=[sol(M,[C(0)]*4+[a,b])for a,b in zip(da,db,strict=True)]
 for j,v in enumerate(vary):
  for i,u in zip(range(13,19),v,strict=True):A[i][j]+=u
 if exact:
  assert [sum(row,C(0))for row in A]==c
  assert [tr(A,w)for w in W[:4]]==Out[:4]
  assert all(res(j)==[C(0)]*len(V6)for j in (4,5))
  assert all(sum((u-v)*F[t][j]for j,(u,v)in enumerate(zip(A[i],old[i],strict=True)))==0
                   for i in range(19)for t in TT)
  assert tr(A,th)==[C(0)]*19
 bush=[pw(v,5)for v in c]
 defect=6*dot(tr(A,wd(p,c,4)),bush)-C(Q(1,132))
 return A,p,c,R,th,defect

if __name__=='__main__':
 if '--interval' in sys.argv:
  B,_=contract()
  A,p,c,R,Theta,defect=build(*B,I,False)
  assert Q('-0.000004294312') < defect.lo <= defect.hi < Q('-0.000004294311')
  print('Real oriented size-eleven defect:',defect.show(),flush=True)
 else:
  from algebraic import numberfield,F
  d,k,_=numberfield()
  A,p,c,R,Theta,defect=build(d,k,F)
  assert defect!=0
  print('Exact strict physical 19-stage build, size-eleven unit defect, all four vector + two true V6 equations.',flush=True)
