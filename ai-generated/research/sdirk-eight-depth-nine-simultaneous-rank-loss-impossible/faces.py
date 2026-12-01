"""Exact original Newton faces, including every common nonzero residual root and its translated polygons."""
from fractions import Fraction as F
from flint import fmpq_poly as Q,fmpz_poly as Z
from math import comb
def trim(P):
 while P and P[-1].is_zero():P.pop()
 return P
def gcdk(P,U,h):
 P=P[:];U=U[:]
 while U:
  c=U[-1].xgcd(h)[1]
  while len(P)>=len(U):
   i=len(P)-len(U);v=P[-1]*c%h
   for j,x in enumerate(U):P[i+j]=(P[i+j]-v*x)%h
   trim(P)
  P,U=U,P
 p=P[-1].xgcd(h)[1];return [v*p%h for v in P]
def xd(A,inf):
 return {(int(-i if inf else i),int(j)):z for(i,j),z in A.to_dict().items()}
def ords(A):
 c={}
 for(i,j),v in A.items():
  if j not in c or c[j][0]>i:c[j]=(i,v)
 return c
def val(d,s):return min(i+j*s for j,(i,z)in d.items())
def face(d,s,zero):
 low=val(d,s);js=[j for j,(i,c)in d.items()if i+j*s==low];return [d[j][1]if j in js else zero for j in range(min(js),max(js)+1)]
def slopes(a):
 return sorted({F(i-h,l-j)for j,(i,c)in a.items()for l,(h,d)in a.items()if j!=l})
def shift(A,s,h):
 den=s.denominator;num=s.numerator;v0=min(den*i+num*j for i,j in A);out={};x=Q([0,1])%h;pw=[Q([1])]
 for _ in range(max(j for i,j in A)):pw.append(pw[-1]*x%h)
 for(i,j),b in A.items():
  i=den*i+num*j-v0
  for k in range(j+1):out[i,k]=out.get((i,k),Q([]))+int(b)*comb(j,k)*pw[j-k]
 return {(i,j):z for(i,j),z in out.items()if not z.is_zero()}
def more(A,B,s,h,mult):
 M=Q(h);a=ords(shift(A,s,M));b=ords(shift(B,s,M));assert 0 in a and 0 in b;ans=F(0);rows=[];count=0
 for t in slopes(a):
  if t<=0:continue
  x=face(a,t,Q([]));y=face(b,t,Q([]));m=len(x)-1
  if not m:continue
  assert len(gcdk(x,y,M))==1;cost=val(b,t);count+=m;ans+=m*cost;rows.append((str(t),m,str(cost)))
 assert count==mult;return ans*h.degree()/s.denominator,rows
def boundary(C,R,inf):
 A=xd(C,inf);B=xd(R,inf);a=ords(A);b=ords(B);assert 0 in a and 0 in b;tot=F(a[max(a)][0]*max(b));rows=[];roots=0
 for s in slopes(a):
  f=Z(face(a,s,0));h=Z(face(b,s,0));n=f.degree()
  if not n:continue
  roots+=n;rp=val(b,s);tot+=n*rp;rows.append(('edge',str(s),n,str(rp)))
  for q,m in f.factor()[1]:
   if not(h%q).is_zero():continue
   add,tab=more(A,B,s,q,m);tot+=add;rows.append(('translation',str(s),str(q),m,str(add),tab))
 assert roots==C.degrees()[1]
 return int(tot),rows
