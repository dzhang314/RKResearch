"""Independent actual strict-tap solves and separately deflated two-terminal affine reads."""
from flint import fq_default_ctx,fq_default_poly_ctx,nmod_poly,fmpz_mod_poly_ctx
from collections import Counter
def primes():
 found=[]
 for p in range(30001,46000,2):
  if any(p%i==0 for i in range(3,int(p**.5)+1,2)):continue
  L=nmod_poly([1,-20,90,-140,70],p)
  if len(L.roots())!=4:continue
  vs=[n for n in range(1,p) if 2*n*n%p==1]
  if len(vs)==2:found.append((p,vs))
  if len(found)==2:return found
def ctrl(p,v):
 I=lambda n:pow(int(n)%p,-1,p);a=(2+2*v)%p;b=(3+4*v)%p;hA=(a-1)*I(2)%p;m=(1+6*v)*I(2)%p;hB=(b-1-m)*I(2)%p
 L=nmod_poly([1,-20,90,-140,70],p);Y=nmod_poly([0,1],p);legibles=sorted(int(z) for z,j in L.roots());assert len(legibles)==4
 def hh(z):return -(z**3/3-z*z-(a+b)*(z*z/2-z)+a*b*(z-1))/(-4*(z*0+1)/3+2*(a+b)-2*a*b)
 def dummy(s):
  # Nonzero arbitrary interpolation peg, not a physical assumption.
  hp=-(s**3*I(3)-s*s-(a+b)*(s*s*I(2)-s)+a*b*(s-1))*I(-4*I(3)+2*(a+b)-2*a*b)%p
  xx=[a,b,s];h=[hA,hB,hp];M=[Y-1,Y*Y*I(2)-Y,Y**3*I(3)-Y*Y];weights=[]
  for i,z in enumerate(xx):
   r,t=[u for j,u in enumerate(xx) if i!=j];weights.append((M[2]-(r+t)*M[1]+r*t*M[0])*I((z-r)*(z-t)))
  return Y**3-Y**4*I(4)+sum(z**3*u for z,u in zip(xx,weights)),sum(z*u for z,u in zip(h,weights))
 trial=[i for i in range(7,45) if i%p not in (a,b)][:4];s0,s1=trial[:2];t0,v0=dummy(s0);t1,v1=dummy(s1);st=(t1-t0)*I(s1-s0);sv=(v1-v0)*I(s1-s0);t0-=s0*st;v0-=s0*sv
 for z in trial[2:]:assert dummy(z)==(t0+z*st,v0+z*sv)
 P0=t0*sv-v0*st;tmp,rem=divmod(P0,st);assert not rem and tmp.degree()==4;tmp=tmp/tmp.leading_coefficient();assert tmp.gcd(st)==1;groups=Counter()
 for ft,mu in tmp.factor()[1]:
  K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,ft.coeffs()))));Q=fq_default_poly_ctx(K);U=Q.gen();Z=Q.gen();y=K.gen() if ft.degree()>1 else K(-int(ft[0]));vl=lambda p:sum((int(z)*y**j for j,z in enumerate(p.coeffs())),y*0);s=-vl(t0)/vl(st);hs=hh(s);k=1+2*U-U*U
  for rv in legibles:
   r=K(rv);g=r/y;x=1-g;c=x-g*U;L0=Q([1,-20,90,-140,70]);ln,rem=divmod(L0,Z-r);assert rem.is_zero()
   for slot,(afr,hfr) in enumerate(((a,hA),(b,hB))):
    A=K(afr);vA=L0(g*A)/K(hfr);vS=L0(g*s)/hs;q=lambda z:((g*s-z)*vA+(z-g*A)*vS)/(g*(s-A))
    # At a Gauss fifth, P1 is proportional to X-r, so h/(X-r)=L_r/q; compare each earlier rear to its own actual ratio.
    n9=ln(c)*q(x)-k*ln(x)*q(c);pc,rd=divmod(n9,U);assert rd.is_zero()
    d=x-g*(2-U);star=ln(d)*q(x)-k*ln(x)*q(d)
    d=x-2*g*U;h=-2+U+4*U*U-U**3;j=4*U**3-12*U*U+3*U+2;rear=h*ln(d)*q(x)+k*j*ln(x)*q(d);arith,rd=divmod(rear,U);assert rd.is_zero() and pc.gcd(arith)==pc.gcd(star)==1
    groups[slot]+=ft.degree()
 assert groups[0]==groups[1]==16;print('independent three-tap fifth interpolation and two separately Gauss-deflated physical terminal reads',p,v,16,16,flush=True)
if __name__=='__main__':
 for p,vs in primes():
  for v in vs:ctrl(p,v)
