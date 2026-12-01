from original import *
from flint import nmod_poly,nmod_mpoly_ctx,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
def modp(a,p):
 return nmod_poly([int(z.p)*pow(int(z.q),-1,p)%p for z in a.coeffs()],p)
def modbi(f,p):
 R=nmod_mpoly_ctx.get(('g','u'),p);assert not any(i or k for i,j,k,h in f.to_dict());return R.from_dict({(j,h):int(q.p)*pow(int(q.q),-1,p)%p for (i,j,k,h),q in f.to_dict().items()})
def transfer(br,p):
 U,a,b,Q,coef,L,objects,uni,div=go(br);J,H,k,x,c,d,mc,uc,D4,F,E=objects;pg,R0,sectors=projected(br);q=modp(R0,p);U,a,b=map(lambda f:modbi(f,p),(U,a,b));res=U.resultant(b,1);dg=res.degrees()[0];rr=nmod_poly([int(res.to_dict().get((j,0),0)) for j in range(dg+1)],p);assert dg==(1712,1952)[br] and q.degree()==R0.degree() and q.gcd(rr).degree()==0
 print('ordinary remaining diagonal vs true reverse common condition',p,br,q.degree(),dg,flush=True);rr=rr%q;assert q.gcd(rr)==1
 for nm,gg in sectors:
  bad=modbi(J if nm=='r8=0' else L(d),p);gred=modp(gg,p);assert gred.degree()==gg.degree() and gred.gcd(gred.derivative()).degree()==0;count=0
  for fi,m in gred.factor()[1]:
   e=fi.degree();F0=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,fi.coeffs()))));R=fq_default_poly_ctx(F0);G=F0.gen() if e>1 else F0(-int(fi[0]));Z=R.gen()
   cv=lambda f:sum((int(z0)*G**j*Z**k for (j,k),z0 in f.to_dict().items()),Z*0)
   u,A,B,bd=map(cv,(U,a,b,bad));assert u.degree()==5 and bd.degree()==(3 if nm=='r8=0' else 4)
   common=u.gcd(A).gcd(B);qbad=u.gcd(bd);assert qbad.degree()==1 and common.degree()==1 and qbad==common
   n=u.gcd(qbad**5).degree();assert n==1
   count+=e
  assert count==gg.degree();print('unique simple exceptional gap after original bad-resultant and all constraints',p,br,nm,count,flush=True)
 return q,rr
if __name__=='__main__':
 for br in (0,1):
  for p in (30119,30137):transfer(br,p)
