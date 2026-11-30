"""Literal real eleven-row entrance; all checked equalities are quotient exact."""
from early import *

def basis(A,b,K):
 piv={}
 for j,(row,r) in enumerate(zip(A,b,strict=True)):
  v=list(row)+[r]
  for k in range(len(row)):
   if not v[k]:continue
   if k not in piv:
    d=v[k];piv[k]=[x/d for x in v];break
   t=v[k];v=[a-t*b if b else a for a,b in zip(v,piv[k],strict=True)]
  else:
   assert not v[-1],('incompatible literal equation',j)
 return piv
def solve(A,b,K):
 P=basis(A,b,K);ans=[K.zero]*len(A[0])
 for j,r in sorted(P.items(),reverse=True):
  ans[j]=r[-1]-sum((a*b for a,b in zip(r[j+1:-1],ans[j+1:],strict=True)),K.zero)
 assert all(sum((a*b for a,b in zip(row,ans,strict=True)),K.zero)==u for row,u in zip(A,b,strict=True))
 return ans
def trans(v):
 return list(map(list,zip(*v,strict=True)))
def ae(A,F,t,K):
 return sum((a*b for a,b in zip(A,F[t])),K.zero)
def tree(A,L,K):
 P={}
 for t in L:P[t]=[prod((size(v)*ae(row,P,v,K) for v in t),start=K.one)for row in A]
 return P
def mpoly(P,K):return [K.from_sympy(c)for c in s.Poly(P,X).all_coeffs()[::-1]]
def pe(P,x,K):
 r=K.zero
 for t in reversed(P):r=r*x+t
 return r
def show(x,K,n=12):return K.to_sympy(x).evalf(n)

E,x0,y0=q(2,7),q(3,7),q(4,7)
F2,C3,W,L=chart(E,x0,y0)
cr=s.CRootOf(C3,1)
K=s.QQ.algebraic_field(cr)
Z,O=K.zero,K.one
e,x,y,z=map(K.from_sympy,[E,x0,y0,cr])
FF,RR=mpoly(F2,K),mpoly(R,K)
TT=catalog(5)
T4=[t for t in TT if size(t)<=4]
assert len(TT)==17 and len(T4)==8
def gamma(c,K=K):return pe(RR,c,K)/pe(FF,c,K)
def build(verbose=True):
 A=[[K.from_sympy(q(v))for v in a]for a in head(E)]
 F8=tree(A,TT,K)
 assert len(basis([F8[t]for t in T4],[Z]*len(T4),K))==6
 assert len(basis(list(F8.values()),[Z]*len(TT),K))==7
 for t in TT:
  assert F8[t][6]==e**(size(t)-1)==(F8[t][4]+F8[t][5])/2
 # Pure nominal deficiency on the actual old-zero coefficient relations:
 # augmented rank rises by 3, and old 0/e rows imply f(0)=f(e)=0.
 assert len(basis([v+[O if j+1==size(t)else Z for j in range(5)]for t,v in F8.items()],[Z]*len(TT),K))==10
 low={t: (x**size(t))/size(t) for t in T4}
 new=solve([F8[t]for t in T4],list(low.values()),K)
 A.append(new)
 F=tree(A,TT,K)
 corr={}
 for t in TT:
  n=size(t)
  d0=(ae(A[6],F,t,K)-e**n/n)/gamma(e)
  d1=(ae(A[8],F,t,K)-x**n/n)/gamma(x)
  if n<=4:assert d0==Z==d1
  h=(d1-d0)/(x-e)
  corr[t]=[d0-e*h,h]
 assert len(basis(list(corr.values()),[Z]*len(TT),K))==2
 for c in (y,z):
  vals=[(c**size(t))/size(t)+gamma(c)*pe(corr[t],c,K)for t in TT]
  A.append(solve(list(F.values()),vals,K))
  F=tree(A,TT,K)
 assert len(basis(list(F.values()),[Z]*len(TT),K))==10
 for i,c in zip([6,8,9,10],[e,x,y,z],strict=True):
  assert sum(A[i],Z)==c
  for t in TT:
   assert F[t][i]==c**(size(t)-1)
   assert ae(A[i],F,t,K)==(c**size(t))/size(t)+gamma(c)*pe(corr[t],c,K)
 c=[sum(a,Z)for a in A]
 large=catalog(9)
 L9=tree(A,large,K)
 assert all(L9[t][6]==(L9[t][4]+L9[t][5])/2 for t in large if size(t)<=8)
 ex=None
 for child in T4:
  if size(child)!=4:continue
  t=(child,child);d=L9[t][6]-(L9[t][4]+L9[t][5])/2
  if d:
   sp=4*(ae(A[4],F,child,K)-ae(A[5],F,child,K))
   assert d==-(sp**2)/4
   ex=(t,d);break
 assert ex is not None
 if verbose:
  print('Eleven literal strict rows; actual through-five prefix ranks old/new = 7/10; two independent primitive error functions.')
  print('First true clocks e,x,y,z:', E,x0,y0,show(z,K))
  print('All 200 actual profiles through eight have exact old-twin relation; square witness through size nine:',show(ex[1],K))
 return A,F,corr,c
if __name__=='__main__':build()
