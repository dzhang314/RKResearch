"""Exact local intersection lower bounds under ordinary point blow-ups; truncated Taylor jets cost only their retained orders."""
from intersections import *
from math import comb
from field_utils import quo
def tjet(P,n,K):
 N=U(n);out={}
 for i,p in enumerate(P[:K+1]):
  q=U(p)
  for j in range(K-i+1):
   if not q:break
   a=q%N
   if a:out[i,j]=a
   q=q.derivative()/(j+1)
 return out
def shift(P,n,m,a,K,swap=False):
 arr={};N=U(n);N/=N.leading_coefficient();ones=[U([1])]
 for i in range(K+m+1):ones.append(ones[-1]*a%N)
 for (i,j),q in P.items():
  if swap:i,j=j,i
  h=i+j-m
  if h>K:continue
  assert h>=0
  if not a:
   if h+j<=K:arr[h,j]=arr.get((h,j),U([]))+q
   continue
  for k in range(min(j,K-h)+1):arr[h,k]=arr.get((h,k),U([]))+(q*ones[j-k]%N)*comb(j,k)
 return {z:q for z,q in arr.items() if q}
def splitlin(E,angles,g0,n):
 angles=list(angles);seeds=[g0]
 gg=g0
 while len(gg)>1:
  gg=E.gcd(gg,[j*c for j,c in enumerate(gg) if j]);seeds.append(gg)
 def by(seed,qs):
  out=[]
  for q in qs:
   dd=E.gcd(q,seed)
   if 1<len(dd)<len(q):out.extend((dd,quo(E,q,dd)))
   else:out.append(q)
  return out
 fs=[angles]
 for q in seeds:fs=by(q,fs)
 if all(len(q)==2 for q in fs):return fs
 # Equal tangent multiplicities cannot be split by squarefree layers alone.
 # At the sole quartic head-infinity base recover the two already linear middle-pair tangents in the same original residue field.
 if n.degree()==4:
  a,b=map(dz,midrows()[:2]);P,Q=lead_at_infty(a),lead_at_infty(b);v,w=jet0(P,n),jet0(Q,n);g=E.gcd(jet(P,n,v),jet(Q,n,w));gg=g
  for j in range(len(g)):
   fs=by(gg,fs)
   if len(gg)<=1:break
   gg=E.gcd(gg,[i*c for i,c in enumerate(gg) if i])
 if all(len(q)==2 for q in fs):return fs
 print('cannot split all tangent factors yet',n.degree(),[len(t)-1 for t in fs],flush=True);return fs
def compute(P,Q,n,K,L,depth=0,trace=False):
 v=min((sum(z) for z in P),default=K+1);w=min((sum(z) for z in Q),default=L+1);assert v<=K and w<=L,('jet exhausted',depth,v,w,K,L)
 if not v or not w:return 0
 h=NF(n);a=[P.get((v-j,j),U([])) for j in range(v+1)];b=[Q.get((w-j,j),U([])) for j in range(w+1)];g=h.gcd(a,b);da=len(h.tr(a))-1;db=len(h.tr(b))-1;g2=h.gcd(g,[j*c for j,c in enumerate(g) if j]);sq=quo(h,g,g2);out=v*w
 if trace:print(' '*depth,'jet',n.degree(),depth,(v,w), 'common',len(g)-1,'squarefree',len(sq)-1,'infinity',(v-da,w-db),flush=True)
 if len(sq)>1:
  for qq in splitlin(h,sq,g,n):
   if len(qq)!=2:continue
   c=-qq[0];out+=compute(shift(P,n,v,c,K-v),shift(Q,n,w,c,L-w),n,K-v,L-w,depth+1,trace)
 if min(v-da,w-db)>0:out+=compute(shift(P,n,v,U([]),K-v,True),shift(Q,n,w,U([]),L-w,True),n,K-v,L-w,depth+1,trace)
 return out
def total(a,b,k=80,trace=True):
 A,B=lead_at_infty(a),lead_at_infty(b);n0=A[0].gcd(B[0]);tot=0
 for nn in [t for t,_ in n0.factor()[1]]+[None]:
  if nn is None:P,Q=revrow(A,len(a)-1),revrow(B,len(b)-1);n=Z([0,1]);tag='inf'
  else:P,Q=A,B;n=nn;tag='fin'
  z=compute(tjet(P,n,k),tjet(Q,n,k),n,k,k,0,trace);tot+=z*n.degree();print('certified local infinity data',tag,n.degree(),z,flush=True)
 D=(len(a)-1)*(len(B)-1)+(len(b)-1)*(len(A)-1);print('certified original projected degree upper bound',D,tot,D-tot,flush=True);return D-tot
if __name__=='__main__':
 for x in (mirror(4)[:2],universal()[:2],midrows()[:2],geom()[:2]):total(*map(dz,x),k=65)
 G=save_pair(0)
 for i in (4,5):total(dz(placement(i)[-1]),dz(G),k=110)
