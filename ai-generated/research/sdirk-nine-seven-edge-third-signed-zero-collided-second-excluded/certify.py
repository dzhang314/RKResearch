"""Original coefficient specialization; complete homogeneous line, kernel and pooled quartic test."""
from pooled import *
from wide import field,Bi,reducer,hashpolys
from flint import nmod_poly as P,nmod_mpoly_ctx as MC,fmpz_mod_ctx as NC,fmpz_mod_poly_ctx as PC,fq_default_ctx as FC,fq_default_poly_ctx as QC
from itertools import combinations
from functools import reduce
import json
root=Path(__file__).resolve().parent
places=[(233,85,86),(1009,277,440)]
def go():
 q,u=Bi(field.q),Bi(field.u);y,F=rows(q,u,Bi,Bi.inverse);rd=reducer(places);bval=lambda h:[int(t[0])for t in rd(h)];vr=lambda v:list(map(int,v.polynomial()))
 H=[[[[bval(t)for t in k]for k in e]for e in r]for r in F]
 yc=bval(y);print('original merged clock (at places)',yc,'all five full cubic-row scalar terms/hash',*hashpolys(t for r in F for e in r for k in e for t in k))
 archive={}
 for ip,(p,qp,up)in enumerate(places):
  R=MC.get(('eta','tau'),p);eta,tau=R.gens();rr=[[[[t[ip]for t in k]for k in e]for e in row]for row in H]
  K0=NC(p);zy,rr0=rows(K0(qp),K0(up),K0,lambda w:K0(1)/w);assert int(zy)==yc[ip]and [[[[int(v)for v in k]for k in e]for e in row]for row in rr0]==rr
  uni=[up,(2-up)%p,3*qp%p,yc[ip]];assert len(set(uni))==4 and all((7*qp-h)%p for h in uni)
  co=[[[(r[2][j][i],-r[1][j][i])for i in(0,1)]for j in range(3)]for r in rr]
  A=[[(a+b*eta)+tau*(c+d*eta)for ((a,b),(c,d))in row]for row in co];m=[d3(*z)for z in combinations(A,3)];assert all(max(f.degrees())<=3 for f in m)
  for t in (0,1):
   def top(f):return P([int(f.to_dict().get((3,j)if not t else(j,3),0))for j in range(4)],p)
   assert reduce(lambda a,b:a.gcd(b),[top(f)for f in m]).is_one()
  assert any(f.to_dict().get((3,3),0)for f in m)
  G=reduce(lambda a,b:a.gcd(b),[f.resultant(h,'tau')for f,h in combinations(m,2)]);g=P([int(G.to_dict().get((j,0),0))for j in range(G.degrees()[0]+1)],p);assert g.degree()==12 and g.gcd(g.derivative()).is_one()
  out=[]
  for md,e in sorted(g.factor()[1],key=lambda z:(z[0].degree(),tuple(map(int,z[0])))):
   K=FC(modulus=PC(p)(list(map(int,md))),fq_type='FQ_NMOD');Z=QC(K);tt=Z.gen();o=K(0);i=K(1);ee=K(list(map(int,P([0,1],p)%md)))
   A=[[Z([K(a)+K(b)*ee,K(c)+K(d)*ee])for ((a,b),(c,d))in r]for r in co];ms=[d3(*z)for z in combinations(A,3)];f=reduce(lambda a,b:a.gcd(b),ms);assert f.degree()==1;t=-f[0]/f[1];B=[[z(t)for z in r]for r in A]
   cr=lambda a,b:[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]]
   E=next(v for a,b in combinations(B,2)for v in [cr(a,b)]if any(t!=o for t in v));assert E[0]!=o and all(sum((a*b for a,b in zip(E,v)),o)==o for v in B);En=[E[1]/E[0],E[2]/E[0],i]
   mat=quart(K(qp),K(up),K,lambda s:i/s,t,En);val=d4(mat);assert val!=o
   out.append(dict(f=list(map(int,md)),tau=vr(t),pi=vr(En[0]),C=vr(En[1]),unit=vr(val)))
  print('both individual projective infinities have unit affine gcd; double infinity fails, affine eta degrees',p,[len(d['f'])-1 for d in out],'each unique finite tau and monic E; every complete pooled 4x4 residual unit')
  archive[str(p)]=dict(q=qp,u=up,y=yc[ip],cubic=rr,eta=out)
 s=json.dumps(archive,sort_keys=True,separators=(',',':'))+'\n';f=root/'controls.json'
 if '--emit'in sys.argv:f.write_text(s)
 else:assert f.read_text()==s
if __name__=='__main__':go()
