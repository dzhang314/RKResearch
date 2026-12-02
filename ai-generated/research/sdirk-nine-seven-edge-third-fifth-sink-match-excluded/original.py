"""Original paired-stencil division, degree-648 sum integrality and exact column-leading cover."""
from system import *
from hashlib import sha256
import json
PL=((233,85,86),(65537,3669,4081))
def tdeg(f):return max((i+j for i,j in f.d),default=-1)
def pi_degree(f):return max((j for i,j in f.d),default=-1)
def main():
 from wide import Bi,reducer,O,I,q,u,x as s,y as p
 M=sysf(q,u,s,p,Bi,Bi.inverse,Bi.exact);td=[[max(map(tdeg,row)),max(map(pi_degree,row))]for row in M]
 assert td==[[2,1],[2,1],[4,3],[4,2],[2,1],[2,1]]
 # Substitution (s,p)=(t,z*t) at total degree four; A_4(z)+z*B_4(z)=0 as a whole row.
 for a,b in zip(M[2],M[3]):
  coeff=lambda f,j:f.d.get((4-j,j),O)
  assert all((coeff(a,j)+(coeff(b,j-1)if j else O)).is_zero()for j in range(6))
 print('original divided six-row tensor, [total degree, product degree]',td,'and all six homogeneous A4(z)+z B4(z)=0')
 from wide import hashpolys
 print('original 36 Hermite row entries (terms, sha256)',*hashpolys(v for r in M for v in r))
 red=reducer(PL);source={}
 for i,row in enumerate(M):
  for j,poly in enumerate(row):
   for (m,n),a in poly.d.items():
    V=red(Bi({(0,0):a}));source[i,j,m,n]=[int(v[0])if v else 0 for v in V]
 out={}
 for k,(pv,qa,ua)in enumerate(PL):
  ctx=MC.get(('s','p'),pv);x,y=ctx.gens();cn=lambda n:ctx.constant(n%pv);iv=lambda h:cn(pow(int(h.to_dict().get((0,0),0)),-1,pv))
  def ex(a,b):r=a//b;assert r*b==a;return r
  A=sysf(cn(qa),cn(ua),x,y,cn,iv,ex);B=[[ctx.from_dict({(m,n):v[k]for (h,l,m,n),v in source.items() if h==i and j==l and v[k]})for j in range(6)]for i in range(6)];assert A==B
  F=[v for I,v in slices(A,cn)];f=F[5];g=F[0]
  def pack(f):return [[int(i),int(j),int(v)]for (i,j),v in sorted(f.to_dict().items())]
  def proj(f,g):
   rc=f.resultant(g,'p').to_dict();assert all(j==0 for i,j in rc);return PP([int(rc.get((i,0),0))for i in range(1+max((i for i,j in rc),default=-1))],pv)
  def leading(h,d):
   assert h.degrees()[1]==d;v=h.to_dict();return PP([int(v.get((i,d),0))for i in range(h.degrees()[0]+1)],pv)
  assert (f.total_degree(),f.degrees()[1],g.total_degree(),g.degrees()[1])==(24,12,33,21)
  gg=proj(f,g);assert gg.degree()==648
  aa,bb=leading(f,12),leading(F[3],15);h,ap,bp=aa.xgcd(bb);assert h.is_one()and aa*ap+bb*bp==h
  print(pv,'original 648 cap attained, first two full product-leading polynomials relatively prime (degrees)',aa.degree(),bb.degree())
  gcd=gg;degrees=[gg.degree()]
  for n,ids in enumerate(([2,4,8,9,11,12],[0,3,7,10,13,14])):
   h=sum((F[j]*int(pow(3+n,t,pv))for t,j in enumerate(ids)),cn(0));r=proj(f,h);degrees.append(r.degree());gcd=gcd.gcd(r)
  assert gcd.degree()==90 and gcd.gcd(gcd.derivative()).is_one();parts=sorted((list(map(int,h))for h,e in gcd.factor()[1]),key=lambda f:(len(f),f));assert sum(len(f)-1 for f in parts)==90
  print(pv,'necessary residue resultants',degrees,'joint squarefree degree 90; field degrees',[len(f)-1 for f in parts]);out[str(pv)]=dict(q=qa,u=ua,mat=[[pack(h)for h in r]for r in A],parts=parts,lead=[list(map(int,v))for v in (aa,bb,ap,bp)])
 st=json.dumps(out,sort_keys=True,separators=(',',':'))+'\n';fp=here/'projection.json';print('all reduced physical rows and projection supports',sha256(st.encode()).hexdigest())
 if '--emit'in sys.argv:fp.write_text(st)
 else:assert fp.read_text()==st
if __name__=='__main__':main()
