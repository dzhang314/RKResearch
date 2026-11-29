"""Original blow-up lower bounds at fourth infinity; finite contacts and t-infinity are distinct."""
from infinity import *
from math import factorial
def lead_at_infty(a):
 d=max(z.degree() for z in a);return [Z([z[d-i] if d-i>=0 else 0 for z in a]) for i in range(d+1)]
def revrow(rows,deg):return [Z([z[j] for j in range(deg,-1,-1)]) for z in rows]
def vpoly(f,n,maxval):
 if not f:return maxval+1
 h=U(f);nn=U(n);j=0
 while j<=maxval and not(h%nn):h=h//nn;j+=1
 return j
def jet0(P,n):
 o=9999
 for i,f in enumerate(P):
  if i>=o:break
  o=min(o,i+vpoly(f,n,o-i))
 return o
def jet(P,n,m):
 nn=U(n);rr=[];P=P[:m+1]
 for k in range(m+1):
  i=m-k;q=U(P[i]) if i<len(P) else U([])
  for _ in range(k):q=q.derivative()
  rr.append(q/factorial(k)%nn)
 return rr
def firstdata(a,b,verbose=True):
 A,B=lead_at_infty(a),lead_at_infty(b);n0=A[0].gcd(B[0]);N=NF(Z([0,1]));total=0
 for n in [t for t,_ in n0.factor()[1]]+[None]:
  if n is None:
   P,Q=revrow(A,len(a)-1),revrow(B,len(b)-1);n=Z([0,1]);loc='infty'
  else:P,Q=A,B;loc='finite'
  v,w=jet0(P,n),jet0(Q,n);h=NF(n);aa,bb=jet(P,n,v),jet(Q,n,w);u=h.gcd(aa,bb);da,db=len(h.tr(aa))-1,len(h.tr(bb))-1;ix=v*w*n.degree();total+=ix
  if verbose:print('original tangent contact',loc,n.degree(),str(n)[:50],v,w,ix,'tangent common affine deg, infinity orders',len(u)-1,v-da,w-db,flush=True)
 print('first-blowup original bound',total,flush=True);return total
if __name__=='__main__':
 for f,q in (mirror(4)[:2],universal()[:2],midrows()[:2],geom()[:2]):firstdata(dz(f),dz(q))
 gg=save_pair(0)
 for i in (4,5):
  print('new index',i,flush=True);firstdata(dz(placement(i)[-1]),dz(gg))
