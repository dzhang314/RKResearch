"""Second-place direct tap/finite-field replay. Head equations are built from predecessor moments."""
from rear import terminal,eip
from flint import fq_default_ctx,fq_default_poly_ctx,nmod_poly,nmod_mpoly_ctx
from itertools import product
def direct(front,i,p=3001,v=0,w=0):
 if not v:v=next(k for k in range(p) if k*k%p==2)
 if not w:w=next(k for k in range(p) if k*k%p==15)
 P=lambda z:nmod_poly(z,p);X=P([0,1]);iv=lambda n:pow(int(n)%p,-1,p)
 aa=(2+v)%p;bb=(2-v if front=='star' else 3+2*v)%p;mm=(0 if front=='star' else (1+3*v)*iv(2))%p
 rr=(iv(2) if not i else (5+w)*iv(10))%p
 def HH(t,A,B,o):return (A*B-(A+B+A*B)*t+(o+(A+B)/2)*t*t-t**3/3)/(-4*o/3+2*(A+B)-2*A*B)
 def point(g,s,y,h,A,B,m,o):
  ha=(A-1)/2;hb=(B-1-m)/2;hs=HH(s,A,B,o);a=A;b=B;e2=(s-a)*(s-b)
  line=lambda x,y,z:((b-z)*x+(z-a)*y)/(b-a)
  l4=lambda z:z**4-2*z**3+9*z*z/7-2*z/7+o/70
  ell=lambda z:line(l4(g*a)/ha,l4(g*b)/hb,z)
  la=lambda z:line(o,(hb+m*ha)/hb,z)
  lt=lambda z:line((a**3+a-1-a**4/4)/ha,(b**3+b-1-m+m*a**3-b**4/4)/hb,z)
  m0=s-1-2*hs;m1=s*s/2-s-2*hs;al=(B*m0-m1)/(B-A);be=m0-al
  d=(l4(g*s)-ell(s)*hs)/e2;ra=(hs+al*ha+be*hb-la(s)*hs)/e2;rt=(s**3-s**4/4+2*hs+al*a**3+be*b**3-lt(s)*hs)/e2
  t0=y-1-2*h;t1=y*y/2-y-2*h;t2=y**3/3-y*y-4*h/3
  taps=[(t2-(b+c)*t1+b*c*t0)/((a-b)*(a-c)) for a,b,c in [(A,B,s),(B,s,A),(s,A,B)]]
  cA=h+sum((tt*hh for tt,hh in zip(taps,(ha,hb,hs))),0)-la(y)*h
  cT=y**3-y**4/4+2*h+sum((tt*hh**3 for tt,hh in zip(taps,(A,B,s))),0)-lt(y)*h
  le=l4(g*y)-ell(y)*h
  return d*cA-ra*le,d*cT-rt*le,d
 # Raw fifth zero homogeneous polynomials are g^4 times both literal h=0 rows.
 K0=fq_default_ctx(p,1,'z');C0=fq_default_poly_ctx(K0)
 def ip(xs,vs,deg):
  z=eip(C0,list(map(K0,xs[:deg+1])),vs[:deg+1]);assert all(z(K0(a))==b for a,b in zip(xs,vs));return z
 gs=list(range(1,12));ss=[j for j in range(12) if j not in (aa,bb)][:6]
 vals=[]
 for sv in ss:
  ve=[point(K0(g),K0(sv),K0(rr)/K0(g),K0.zero(),K0(aa),K0(bb),K0(mm),K0.one()) for g in gs]
  vals.append([ip(gs,[row[k]*K0(g)**4 for row,g in zip(ve,gs)],8) for k in (0,1)])
 U=nmod_mpoly_ctx.get(('g','s'),p);pol=[]
 for k in (0,1):
  d={}
  for j in range(9):
   ff=ip(ss,[row[k][j] for row in vals],3)
   for n,co in enumerate(ff.coeffs()):
    if co!=K0.zero():d[j,n]=int(co)
  pol.append(U.from_dict(d))
 res=pol[0].resultant(pol[1],1);gm=P([int(res.to_dict().get((j,0),0)) for j in range(res.degrees()[0]+1)])
 assert gm.degree()==40
 for _ in range(9):gm,re=divmod(gm,X);assert not re
 assert gm[0];gm=gm//gm.gcd(gm.derivative());assert gm.degree()==(17 if front=='star' else 28)
 hcoef=HH(C0.gen(),K0(aa),K0(bb),K0.one());hm=P([int(z) for z in hcoef.coeffs()])
 for ix,N in ((4,hm),(5,gm)):
  cnt=0
  for fac,_ in N.factor()[1]:
   n=fac.degree();K=fq_default_ctx(p,(2 if ix==4 else 1)*n,'z');C=fq_default_poly_ctx(K);Y=C.gen();o=K.one();z=K.zero()
   roots=C([K(int(c)) for c in fac.coeffs()]).roots();assert len(roots)==n;t=roots[0][0]
   A=K(aa);B=K(bb);m=K(mm);r=K(rr);ha=(A-1)/2;hb=(B-1-m)/2
   if ix==4:
    s=t;g=r/s
    e0,t0,d=point(g,s,Y,z,A,B,m,o);e1,t1,_=point(g,s,Y,o,A,B,m,o)
    ea=e1-e0;et=t1-t0;f,rem=divmod(e0*et-t0*ea,(Y-A)*(Y-B)*(Y-s));assert not rem and f.degree()==2
    roots=f.roots();assert sum(j for _,j in roots)==2
    for y,_ in roots:
     h=-e0(y)/ea(y) if ea(y)!=z else -t0(y)/et(y)
     assert e0(y)+h*ea(y)==t0(y)+h*et(y)==z
     terminal(C,K,g,A,B,ha,hb,y,h,1-g,r,p,True);cnt+=n
   else:
    g=t;y=r/g
    pp=[sum((K(int(a))*g**j*Y**k for (j,k),a in f.to_dict().items()),C.zero()) for f in pol]
    gcd=pp[0].gcd(pp[1]);assert gcd
    roots=gcd.roots();assert sum(k for _,k in roots)==gcd.degree()
    for s,_ in roots:
     if s in (A,B,y,(1-g)/g):continue
     hs=HH(s,A,B,o);S=lambda z0:z0**3-3*z0*z0/2+3*z0/5-o/20
     if hs==z or S(g*s)==z:continue
     a,b,d=point(g,s,y,z,A,B,m,o);assert a==b==z and d!=z
     terminal(C,K,g,A,B,ha,hb,s,hs,1-g,r,p,True);cnt+=n
  assert cnt==(6 if ix==4 else 13 if front=='star' else 21)
  print('independent raw predecessor fourth/fifth and original terminal gcd',p,front,i,'silent zero',ix,'complete weighted head count',cnt,flush=True)
if __name__=='__main__':
 for f,i in product(('star','arithmetic'),range(2)):direct(f,i)
