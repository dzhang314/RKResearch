"""The true R4 cardinal and squared-moment fit in symmetric individual-pair coordinates. No singleton-quartic formula or generic pole reconstruction is imported."""
from math import comb
from fractions import Fraction
from pathlib import Path
import json
data=json.loads(Path(__file__).with_name('parameter.json').read_text())
def run(p,q,full):
 iv=lambda a:pow(a%p,-1,p)
 def poly(a,v):return sum(s*pow(v,j,p)for j,s in enumerate(a))%p
 def Ksec(j):
  def read(s):x=Fraction(s);return x.numerator*iv(x.denominator)%p
  return [poly(list(map(read,f)),q)for f in data[j]]
 ns,ds=Ksec('product_num'),Ksec('product_den');assert not poly(data['D'],q)
 c=3*q%p;T=(2+7*q)%p;mu=[]
 for i in range(5):
  f=[comb(i,j)*(-1)**(i-j)%p for j in range(i+1)]
  for _ in range(4):f=[(x-y)%p for x,y in zip([0]+[a*iv(j+1)for j,a in enumerate(f)],f+[0])]
  mu.append(sum(y*pow(T,j,p)*iv(j+1)for j,y in enumerate(f))%p)
 def rr(rows):
  A=[row[:]for row in rows];n=len(A[0])-1;ij=[]
  for j in range(n):
   i=len(ij);k=next((k for k in range(i,len(A))if A[k][j]%p),None)
   if k is None:continue
   A[i],A[k]=A[k],A[i];h=iv(A[i][j]);A[i]=[v*h%p for v in A[i]]
   for k in range(len(A)):
    if i!=k and A[k][j]:
     h=A[k][j];A[k]=[(t-h*v)%p for t,v in zip(A[k],A[i])]
   ij.append(j)
  return A,ij
 def one(w,P):
  s=(6-w)%p;D=(1+w*P*iv(4))%p;vv=((s-2)*P+24*s-4*s*s-16)%p
  if not D*vv:return 'outside'
  B=(16*D*iv(vv))%p
  if not all(v%p for v in [D-1,B-1,D-B,2-B,P,s*s-4*P,c*c-2*c+B-1,c*c-s*c+P]):return 'outside'
  def rem(s,b):
   r=[(1,0),(0,1)]
   for _ in range(3):a,c0=r[-1];r.append((-c0*b%p,(a+c0*s)%p))
   return r
  uf=rem(2,B-1);xf=rem(s,P)
  # Five pure scalar and three true e rows from the six original weights, with an extra W_c e_c unknown.
  A=[[int(i==0),*uf[i],*xf[i],pow(c,i,p),0,mu[i]]for i in range(5)]
  A += [[int(i==0),*(B*a%p for a in uf[i]),*(D*a%p for a in xf[i]),0,pow(c,i,p),0]for i in range(3)]
  tr,js=rr(A)
  if any(r[-1]for r in tr[len(js):]):return 'inconsistent'
  if len(js)!=7:return 'rank-drop'
  W,U,_,V,_,WC,VE=[r[-1]for r in tr[:7]]
  if not WC:return 'zero-third-read'
  if (WC*(W+B*B*U+D*D*V)+VE*VE)%p:return 'nonzero-square'
  assert not (P*poly(ds,w)-poly(ns,w))%p
  return 'zero-square'
 totals={};num=0;outside=sweep=0
 for w in range(p):
  nw,dw=poly(ns,w),poly(ds,w);assert nw or dw
  if full:vals=range(p)
  else:vals=sorted({(w*j+j**2+2)%p for j in range(1,8)}|({nw*iv(dw)%p}if dw else set()))
  for P in vals:
   k=one(w,P);totals[k]=totals.get(k,0)+1;sweep+=1
  num+=bool(dw)
 assert totals.get('zero-square',0)>15
 print('literal R4-cardinal/squared-moment section',p,q,'pairs',sweep,'nonzero slopes',num,'counts',sorted(totals.items()))
if __name__=='__main__':run(103,11,True);run(331,17,False)
