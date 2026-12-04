
"""Exact fixed-field first columns and five reflected equations at physical eleven."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/
    "erk12-nineteen-protected-four-four-neutral-complementary-paired-p-sixteen-complete"))
from lobatto import K,roots,monic,J,ev,orbits
from itertools import permutations,combinations
def run(pi):
 a,h,c,d,e=oo=[roots[k] for k in pi];va,t,u,y,x=s=[1-j for j in oo];N=[K(0),*roots];F=monic(N);G=lambda j:J(F,j)
 def kv(k):
  p=monic(i for i in N if i!=k);return [(J(p,j)-G(j)*J(p,a)/G(a))/ev(p,k) for j in oo]
 def b(j):
  p=monic(i for i in [*N,K(1)] if i!=j);return J(p,K(1))/ev(p,j)
 od=b(d)*y*y*(y/x-K(3)/2);oe=-b(e)*x*x/2
 va0,kh=kv(a),kv(h)
 dd=od*(va0[2]*kh[3]-kh[2]*va0[3]);de=oe*(va0[2]*kh[4]-kh[2]*va0[4])
 assert dd+de
 z=(y*dd+x*de)/(dd+de);occ=[str(j) for j,v in enumerate([*s,K(0),K(1)]) if v==z]
 oc=-(od*(y-z)*va0[3]+oe*(x-z)*va0[4])/((u-z)*va0[2]) if z!=u else K(0)
 ki0=-(oc*va0[2]+od*va0[3]+oe*va0[4]);kih=-(oc*kh[2]+od*kh[3]+oe*kh[4])
 assert dd+de and not occ and oc and ki0 and kih and kh[1] and kh[2] and kh[3] and kh[4]
 sf=dict(I=z,H=t,C=u,D=y,E=x);bw={k:b(j) for k,j in zip('HCDE',(h,c,d,e))}|dict(I=K(0));ow=dict(I=K(1),H=K(0),C=oc,D=od,E=oe)
 sr={j:ow[j]/(sf[j]-t) for j in 'ICDE'}
 sr['H']=-(sr['I']*kih+sr['C']*kh[2]+sr['D']*kh[3]+sr['E']*kh[4])/kh[1]
 assert sr['H']
 receipts=[]
 for pp in permutations('IHC'):
  order=list(pp);A0={(i,j):K(0) for i in sf for j in sf}
  def rhs(j):return [bw[j]*sf[j]**2/2+ow[j],bw[j]*sf[j]**3/3+2*x*ow[j]/3]
  A0['E','D']=rhs('D')[0]/(bw['E']*x)
  assert bw['E']*x*x*A0['E','D']==rhs('D')[1]
  ed=[(order[i],order[j]) for i in range(3) for j in range(i)]
  def lag(i,r,ns):
   rr=K(1)
   for j in ns:
    if j!=i:rr*= (r-sf[j])/(sf[i]-sf[j])
   return rr
  def evs(taps):
   A=dict(A0)
   for ij,vv in zip(ed,taps):A[ij]=vv
   for j in order:
    v0,v1=rhs(j)
    v0-=sum(bw[i]*sf[i]*A[i,j] for i in order)
    v1-=sum(bw[i]*sf[i]**2*A[i,j] for i in order)
    A['D',j]=(v1-x*v0)/(bw['D']*y*(y-x))
    A['E',j]=(v0-bw['D']*y*A['D',j])/(bw['E']*x)
   def off(j,rr,nn):return rr[j]/sr[j]-sum(lag(k,sf[j],nn)*rr[k]/sr[k] for k in nn)
   def rs(n):return {j:sum(bw[k]*sf[k]**(n-1)*A[k,j] for k in sf)-bw[j]*sf[j]**n/n for j in sf}
   om={j:sum(ow[k]*A[k,j] for k in sf) for j in sf};R4=rs(4);R5=rs(5)
   return [off('C',om,'IDE'),off('C',R4,'IDE'),off('H',om,'IDE'),off('H',R4,'IDE'),off('H',R5,'ICDE')]
  vals=evs([0]*3);eq=[[] for i in vals]
  for jj in range(3):
   va1=evs([K(int(k==jj)) for k in range(3)])
   for i in range(5):eq[i].append(va1[i]-vals[i])
  def rnk(tab):
   ar=[list(vv) for vv in tab];rk=0
   for k in range(len(ar[0])):
    at=next((j for j in range(rk,len(ar)) if ar[j][k]),None)
    if at is None:continue
    ar[at],ar[rk]=ar[rk],ar[at];base=ar[rk]
    for row in ar[rk+1:]:
     if row[k]:
      lam=row[k]/base[k];row[k:]=[row[l]-lam*base[l] for l in range(k,len(base))]
    rk+=1
   return rk
  pair=(rnk(eq),rnk([v+[w] for v,w in zip(eq,vals)]));receipts.append(pair)
 return receipts

for ix in orbits():
 receipts=run(ix)
 assert receipts==[(3,4)]*6
 print("PASS",''.join(map(str,ix)),"fixed exterior, nonzero two taps; all six (3,4) ranks")
