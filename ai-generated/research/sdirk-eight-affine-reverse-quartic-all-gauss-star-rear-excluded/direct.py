from literal import *
def run(p,v,b,fr,tm,ga):
 I=lambda z:pow(z,-1,p);Z=nmod_poly([0,1],p);ell=lambda x:hor([1,-20,90,-140,70],x);C=lambda x:prod((x-r for r in ga if r!=b),start=x*0+1);A=(2+2*v)%p;B=(2-2*v if fr else 3+4*v)%p;m=(0 if fr else (1+6*v)*I(2))%p;a=(A-1)*I(2)%p;hB=(B-1-m)*I(2)%p
 xx=1-Z;rd=2*(xx-Z)-b;hh=4*Z-b;qr=lambda x:(Z*B-x)*ell(Z*A)*I(a)+(x-Z*A)*ell(Z*B)*I(hB)
 if tm:
  u0=xx-b;k0=Z*Z+2*Z*u0-u0*u0;G,br=divmod(C(rd)*qr(xx)*Z*Z-k0*C(xx)*qr(rd),rd-xx);assert not br
 else:G=C(xx)+Z*Z*(xx-hh)
 assert G.degree()==(9 if tm else 3);out=Counter()
 for gf,nn in G.factor()[1]:
  dg=gf.degree();F=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,gf.coeffs()))));U=fq_default_poly_ctx(F);Y=U.gen();g=F.gen() if dg>1 else F(-int(gf[0]));x=1-g;r=4*g-b;d=2*(x-g)-b
  ql=lambda z:(g*B-z)*ell(g*A)*I(a)+(z-g*A)*ell(g*B)*I(hB)
  if tm:
   u=(x-b)/g;k=1+2*u-u*u;tail=(b+d,b*d);assert C(d)*ql(x)==k*C(x)*ql(d)
  else:
   k=C(r)*ql(x)/(C(x)*ql(r));tail=(2*(x-g),(x-g)**2-g*g*(2-k));kd=(Y*Y-tail[0]*Y+tail[1])*(Y-r);assert C(Y)-k*C(x)*ql(Y)/ql(x)==kd
  out+=check(p,v,b,fr,ga,gf,F,g,tail,tm,d,k)
 print('independent original star-tail root product and nodal missing clocks',p,v,b,fr,tm,sorted(out.items()),flush=True)
if __name__=='__main__':
 for p in (15233,15289):
  ga=sorted(int(z) for z,n in nmod_poly([1,-20,90,-140,70],p).roots());vv=[j for j in range(p) if 2*j*j%p==1]
  for v,b,fr,tm in product(vv,ga,(True,False),(False,True)):
   if tm or not fr:run(p,v,b,fr,tm,ga)
