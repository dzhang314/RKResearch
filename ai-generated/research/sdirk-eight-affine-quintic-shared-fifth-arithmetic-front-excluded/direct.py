from flint import nmod_poly,nmod_mpoly_ctx,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
from math import prod
from itertools import permutations
def hor(cs,x):
 z=x*0
 for c in list(cs)[::-1]:z=z*x+c
 return z
def det(rows):
 n=len(rows);return sum(((-1)**sum(t[i]>t[j] for i in range(n) for j in range(i+1,n))*prod(rows[i][t[i]] for i in range(n)) for t in permutations(range(n))),rows[0][0]*0)
def run(p,v):
 I=lambda z:pow(z,-1,p);A=(2+2*v)%p;B=(3+4*v)%p;m=(1+6*v)*I(2)%p;a=(A-1)*I(2)%p;b=(B-1-m)*I(2)%p;R=nmod_mpoly_ctx.get(('g','s','y'),p);g,s,Y=R.gens();one=R.constant(1);be=g*Y;L=lambda z:hor([1,-20,90,-140,70],z)*I(70);l1=lambda t:t-I(2);l2=lambda t:t*t-t+I(6);l3=lambda t:t**3-3*I(2)*t*t+3*I(5)*t-I(20);K=lambda z:1+12*l1(z)*l1(be)+180*l2(z)*l2(be)+2800*l3(z)*l3(be)
 la,lb,ka,kb=L(g*A),L(g*B),K(g*A),K(g*B);CL=a*kb-b*ka;CK=b*la-a*lb;C=lambda z:CL*L(z)+CK*K(z)
 H=-(s**3*I(3)-s*s-(A+B)*(s*s*I(2)-s)+A*B*(s-1))*I(-4*I(3)+2*(A+B)-2*A*B);ss=(s-A)*(s-B);D0=(B-A)*ss
 def div(f,d):z,r=divmod(f,d);assert not r;return z
 E=div(det([[la,ka,a],[lb,kb,b],[L(g*s),K(g*s),H]]),ss*g)
 t2=A**3-A**4*I(4)+2*a;t3=B**3-B**4*I(4)+2*b+m*A**3
 f0=s-1-2*H;f1=s*s*I(2)-s-2*H;q=(B*f0-f1)*I(B-A);t4=s**3-s**4*I(4)+2*H+A**3*q+B**3*(f0-q)
 F0=Y-1;F1=Y*Y*I(2)-Y;F2=Y**3*I(3)-Y*Y
 w=[(F2-(B+s)*F1+B*s*F0)*(s-B),-(F2-(A+s)*F1+A*s*F0)*(s-A),(F2-(A+B)*F1+A*B*F0)*(B-A)];t5=(Y**3-Y**4*I(4))*D0+sum(z*t**3 for z,t in zip(w,(A,B,s)))
 mat=[[a*one,A*a,la],[b*one,B*b,lb],[H,s*H,L(g*s)],[0*one,0*one,D0*L(be)]];tau=[t2,t3,t4,t5];Ah=[a,b+m*a,H+a*q+b*(f0-q),a*w[0]+b*w[1]+H*w[2]]
 subrow=lambda z:div(det([r+[t] for r,t in zip(mat,z)]),ss*D0)
 tdet,adet=subrow(tau),subrow(Ah);M=div(det([r[:2]+[t,z] for r,t,z in zip(mat,tau,Ah)]),ss*D0)
 pa,pb=E.resultant(tdet,0),E.resultant(adet,0);ya,yb=pa.resultant(M,1),pb.resultant(M,1);un=lambda z:nmod_poly([int(z.to_dict().get((0,0,j),0)) for j in range(z.degrees()[2]+1)],p);u=nmod_poly([0,1],p);J5=u**3-(3+3*(A+B)*I(2))*u*u+3*(A+B+A*B)*u-3*A*B;common=un(ya).gcd(un(yb));fx=div(common,J5**18);assert fx.degree()==149 and J5.degree()==3 and fx.gcd(J5)==1 and len(J5.roots())==3
 n=[0,0]
 for f,e in fx.factor()[1]+J5.factor()[1]:
  assert e==1;degree=f.degree();F=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,f.coeffs()))));P=fq_default_poly_ctx(F);yy=F.gen() if degree>1 else F(-int(f[0]));U=P.gen()
  def ev(z,s0=None):
   z0=P.zero()
   for (i,j,k),d in z.to_dict().items():
    if s0 is None:assert i==0;z0+=int(d)*yy**k*U**j
    else:z0+=int(d)*yy**k*s0**j*U**i
   return z0
  pt,ph,m0=ev(pa),ev(pb),ev(M);s4=m0.gcd(pt).gcd(ph)
  if J5%f==0:
   assert s4==U-yy;md,rest=divmod(m0,U-yy);assert rest.is_zero() and md.degree()==1 and md.gcd(pt).gcd(ph)==1;continue
  assert s4.degree()==1;sv=-s4[0]/s4[1];gg=ev(E,sv).gcd(ev(tdet,sv)).gcd(ev(adet,sv));assert gg.degree()==1;h=-gg[0]/gg[1];bbeta=h*yy;q=h*sv;x=1-h;L0=lambda z:hor([1,-20,90,-140,70],z)/70;l10=lambda t:t-F(1)/2;l20=lambda t:t*t-t+F(1)/6;l30=lambda t:t**3-3*t*t/2+3*t/5-F(1)/20;K0=lambda t:1+12*l10(t)*l10(bbeta)+180*l20(t)*l20(bbeta)+2800*l30(t)*l30(bbeta);cp=ev(CL,sv)(h)*L0(U)+ev(CK,sv)(h)*K0(U)
  c=x-h*U;k=1+2*U-U*U;cn=hor(cp.coeffs(),c)
  for rear in (True,False):
   d=x-h*(2-U if rear else 2*U);S0=-2+U+4*U*U-U**3;J=2+3*U-12*U*U+4*U**3
   if rear:
    sig=2*(x-h);pi=x*x+x*sig+sig*sig+(cp[3]*(x+sig)+cp[2]+cp(x)/(h*h))/cp[4];qu=U*U-2*U+(x*x-sig*x+pi)/(h*h)
   else:
    qu,rm=divmod(S0*hor(cp.coeffs(),d)+2*J*cn-k*J*cp(x),U*U);assert rm.is_zero() and qu.degree()==5
   P0=lambda z:P([z]);one=P.one();nm=lambda z:z%qu
   def inv(z):
    a,b,c=z.xgcd(qu);assert a==one;return b
   rho=lambda z:nm((k*(z-c)*cp(x)+(x-z)*cn)*inv(nm(k*(x-c))))
   sites=[P0(h*A),P0(h*B),P0(x),c,d];rat=[nm(rho(t)*inv(nm(hor(cp.coeffs(),t)))) for t in sites[:2]]+[one,inv(nm(k)),inv(nm(k)) if rear else nm(-S0*inv(nm(k*J)))]
   V=P.zero()
   for j,(t,rr) in enumerate(zip(sites,rat)):
    w=nm(rr*(t-bbeta)*L0(t))
    for i,tt in enumerate(sites):
     if i!=j:w=nm(w*(q-tt)*inv(nm(t-tt)))
    V=nm(V+w)
   obstruction=nm(cp(q)*V-rho(P0(q))*(q-bbeta)*L0(q));assert qu.gcd(obstruction)==one
   n[0 if rear else 1]+=degree*qu.degree()
 assert n==[298,745];print('independent actual zero fifth rank minors; separate projections and five anchors',p,v,ya.degrees()[2],yb.degrees()[2],common.degree(),fx.degree(),n,flush=True)
if __name__=='__main__':
 import sys
 for p in list(map(int,sys.argv[1:])) or (3121,4919):
  vs=nmod_poly([-1,0,2],p).roots();assert len(vs)==2
  for v,e in vs:run(p,int(v))
