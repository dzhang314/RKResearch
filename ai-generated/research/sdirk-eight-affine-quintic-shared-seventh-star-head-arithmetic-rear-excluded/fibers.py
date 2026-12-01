from original import original
from flint import nmod_mpoly_ctx
from rankloss import normres
from flint import nmod_poly,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from collections import Counter
from math import prod
def run(p,aff):
 K,G,Phi,B,H,rem,pi=original(aff);ctx=nmod_mpoly_ctx.get(('q','r','g'),p)
 def red(f):return ctx.from_dict({t:int(a.p)*pow(int(a.q),-1,p)%p for t,a in f.to_dict().items()})
 kk,ff,gg,bb,pi,rq,*hh=map(red,(K,Phi,G,B,pi,rem,*H));raw=kk.resultant(bb,1);assert (rq*pi**27 if aff else rq)==raw and gg.resultant(ff,0)==bb*ctx.gens()[2]**2
 un=lambda f:nmod_poly([int(f.to_dict().get((0,0,i),0)) for i in range(f.degrees()[2]+1)],p);diag=un(rq);base=Counter();recs=[]
 assert diag.degree()==(1046 if aff else 237) and diag.gcd(diag.derivative())==1 and diag.gcd(un(pi))==1
 def hor(cs,z):
  q=z*0
  for a in list(cs)[::-1]:q=q*z+a
  return q
 for fg,ng in diag.factor()[1]:
  deg=fg.degree();F=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,fg.coeffs()))));P0=fq_default_poly_ctx(F);G0=F.gen();X=P0.gen();e0=lambda a:sum((int(co)*G0**k*X**j for (i,j,k),co in a.to_dict().items()),P0.zero());ka,ba=e0(kk),e0(bb);rt=ka.gcd(ba);base['r parents',ng,ka.degree(),ba.degree(),rt.degree()]+=deg
  assert (ng,ka.degree(),ba.degree(),rt.degree())==(1,15 if aff else 3,24,1)
  be=-rt[0]/rt[1];gl=G0;ev=lambda q:sum((int(co)*X**i*be**j*gl**k for (i,j,k),co in q.to_dict().items()),P0.zero());fh,gh=ev(ff),ev(gg);ug=fh.gcd(gh);base['gap',ng,fh.degree(),gh.degree(),ug.degree()]+=deg
  assert (fh.degree(),gh.degree(),ug.degree())==(5,3,1)
  U=-ug[0]/ug[1];x=1-gl;c=x-gl*U;d=x-2*gl*U;k0=1+2*U-U**2;h0=-2+U+4*U**2-U**3;j0=2+3*U-12*U**2+4*U**3;cp=P0([ev(q)[0] for q in hh]); # true profile is proportional to cp
  A=F(int(nmod_poly([2,-4,1],p).roots()[0][0]));B=4-A;a=(A-1)/2;b=(B-1)/2;delta=cp(gl*A)/a
  sites=[gl*A,gl*B,x,c,d];guard=[gl,delta,cp(be),k0,h0,j0,cp(gl*B),prod((t-z for i,t in enumerate(sites) for z in sites[:i]),start=F(1))]
  bad=[i for i,z in enumerate(guard) if z.is_zero()]
  assert not bad and all(not (t-be).is_zero() for t in sites);assert cp(gl*B)==delta*b and not cp[4].is_zero()
  rho=(k0*(X-c)*cp(x)+(x-X)*cp(c))/(k0*(x-c));L=hor([1,-20,90,-140,70],X)/70;Q=(X-be)*L;rat=[rho(t)/cp(t) for t in sites[:2]]+[F(1),1/k0,-h0/(k0*j0)];V=P0.zero()
  for j,t in enumerate(sites):V+=Q(t)*rat[j]*prod(((X-z)/(t-z) for i,z in enumerate(sites) if i!=j),start=P0.one())
  D=cp*V-rho*Q;BB,ee=divmod(D,prod((X-z for z in sites),start=P0.one()));assert ee.is_zero()
  E=hor(cp.coeffs(),gl*X)+delta*(X**3-9*X**2+18*X-6)/8;E,ee=divmod(E,(X-A)*(X-B));assert ee.is_zero()
  GG=E.gcd(hor(BB.coeffs(),gl*X));base['actual fourth',ng,E.degree(),BB.degree(),GG.degree()]+=deg
  assert (E.degree(),BB.degree(),GG.degree())==(2,3,0);ww=int(normres(E,hor(BB.coeffs(),gl*X)).norm());assert ww;recs.append((deg,ww))
 assert sum(d for d,v in recs)==diag.degree();print('complete calibrated star/arithmetic seventh',p,aff,sorted(base.items(),key=str),flush=True);return recs
