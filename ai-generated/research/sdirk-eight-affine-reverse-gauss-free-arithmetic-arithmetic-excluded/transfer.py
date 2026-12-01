from projection import *
from flint import nmod_poly,nmod_mpoly_ctx,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
def cvp(aa,p):
 return nmod_poly([int(x.p)*pow(int(x.q),-1,p)%p for x in aa.coeffs()],p)
def cvq(aa,p,z):
 return cvp(aa[0],p)+z*cvp(aa[1],p)
def cvz(f,p,z):
 R=nmod_mpoly_ctx.get(('g','u'),p);dd={}
 for (i,j,k,h,n,t),rr in f.to_dict().items():
  assert not any((i,k,n));dd[j,h]=(dd.get((j,h),0)+int(rr.p)*pow(int(rr.q),-1,p)*(z if t else 1))%p
 return R.from_dict(dd)
def transfer(data,p,z):
 U,A,B,rem,mu,bad=data;uh,ah,bh,bd=map(lambda f:cvz(f,p,z),(U,A,B,bad));assert (uh.degrees(),ah.degrees(),bh.degrees())==((14,5),(172,20),(464,96))
 fromres=lambda t:nmod_poly([int(t.to_dict().get((j,0),0)) for j in range(t.degrees()[0]+1)],p)
 uu=fromres(uh.resultant(ah,1));vv=fromres(uh.resultant(bh,1));R=cvq(rem,p,z);gg=cvq(pair(mu),p,z)
 assert uu.degree()==1140 and vv.degree()==3664 and R.degree()==deg(rem) and not uu%R and vv.gcd(R)==1
 print('full two diagonal and generic coprime degrees',p,z,uu.degree(),vv.degree(),R.degree(),flush=True)
 assert gg.degree()==36 and gg.gcd(gg.derivative()).degree()==0;cnt=0
 for fi,m in gg.factor()[1]:
  n=fi.degree();F=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,fi.coeffs()))));E=fq_default_poly_ctx(F);G=F.gen() if n>1 else F(-int(fi[0]));V=E.gen()
  cv=lambda ff:sum((int(a)*G**j*V**k for (j,k),a in ff.to_dict().items()),V*0)
  f,a,b,d=map(cv,(uh,ah,bh,bd));assert f.degree()==5 and d.degree()==4
  h=f.gcd(d);h1=f.gcd(a);h2=h1.gcd(b);print('  gap control',p,z,n,h.degree(),h1.degree(),h2.degree(),flush=True)
  assert h.degree()==1 and h2==h and f.gcd(h**5).degree()==1;cnt+=n
 assert cnt==36;return R,vv%R
if __name__=='__main__':
 data=projected()
 for p,zz in ((30119,(4375,25744)),(30137,(8208,21929))):
  for z in zz:transfer(data,p,z)
