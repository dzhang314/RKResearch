from flint import nmod_poly,nmod_mpoly_ctx,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
from math import prod
from itertools import permutations
def hor(cs,x):
 z=x*0
 for c in list(cs)[::-1]:z=z*x+c
 return z
def det(rows):
 n=len(rows);return sum(((-1)**sum(t[i]>t[j] for i in range(n) for j in range(i+1,n))*prod(rows[i][t[i]] for i in range(n)) for t in permutations(range(n))),rows[0][0]*0)
def run(p,A,Y0):
 I=lambda z:pow(z,-1,p);B=(4-A)%p;a=(A-1)*I(2)%p;b=(B-1)*I(2)%p;R=nmod_mpoly_ctx.get(('g','s'),p);g,s=R.gens();one=R.constant(1);Y=(3*s-1)*I(2) if Y0 is None else Y0*one;be=g*Y;L=lambda z:hor([1,-20,90,-140,70],z)*I(70);l1=lambda t:t-I(2);l2=lambda t:t*t-t+I(6);l3=lambda t:t**3-3*I(2)*t*t+3*I(5)*t-I(20);K=lambda z:1+12*l1(z)*l1(be)+180*l2(z)*l2(be)+2800*l3(z)*l3(be)
 la,lb,ka,kb=L(g*A),L(g*B),K(g*A),K(g*B);CL=a*kb-b*ka;CK=b*la-a*lb;C=lambda z:CL*L(z)+CK*K(z)
 H=-(s**3*I(3)-s*s-(A+B)*(s*s*I(2)-s)+A*B*(s-1))*I(-4*I(3)+2*(A+B)-2*A*B);ss=(s-A)*(s-B);D0=(B-A)*ss
 def div(f,d):z,r=divmod(f,d);assert not r;return z
 E=div(det([[la,ka,a],[lb,kb,b],[L(g*s),K(g*s),H]]),ss*g)
 t2=A**3-A**4*I(4)+2*a;t3=B**3-B**4*I(4)+2*b
 f0=s-1-2*H;f1=s*s*I(2)-s-2*H;q=(B*f0-f1)*I(B-A);t4=s**3-s**4*I(4)+2*H+A**3*q+B**3*(f0-q)
 F0=Y-1;F1=Y*Y*I(2)-Y;F2=Y**3*I(3)-Y*Y
 w=[(F2-(B+s)*F1+B*s*F0)*(s-B),-(F2-(A+s)*F1+A*s*F0)*(s-A),(F2-(A+B)*F1+A*B*F0)*(B-A)];t5=(Y**3-Y**4*I(4))*D0+sum(z*t**3 for z,t in zip(w,(A,B,s)))
 T=div(det([[a*one,A*a,la,t2],[b*one,B*b,lb,t3],[H,s*H,L(g*s),t4],[0*one,0*one,D0*L(be),t5]]),ss*D0)
 Ah=[a,b,H+a*q+b*(f0-q),a*w[0]+b*w[1]+H*w[2]];assert not det([r+[t] for r,t in zip([[a*one,A*a,t2],[b*one,B*b,t3],[H,s*H,t4],[0*one,0*one,t5]],Ah)])
 raw=E.resultant(T,1);un=lambda f:nmod_poly([int(f.to_dict().get((i,0),0)) for i in range(f.degrees()[0]+1)],p);dg=un(raw)
 if Y0 is not None:dg=div(dg,un(div(C(be),g)));assert dg.degree()==17
 else:assert dg.degree()==74
 n=[0,0]
 for f,e in dg.factor()[1]:
  assert e==1;degree=f.degree();F=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,f.coeffs()))));P=fq_default_poly_ctx(F);h=F.gen() if degree>1 else F(-int(f[0]));U=P.gen()
  ev=lambda z:sum((int(a)*h**i*U**j for (i,j),a in z.to_dict().items()),P.zero());ee,tt=ev(E),ev(T);c4=ee.gcd(tt);assert c4.degree()==1;sv=-c4[0]/c4[1];yy=F(Y0) if Y0 is not None else (3*sv-1)/2;bbeta=h*yy;q=h*sv;x=1-h;L0=lambda z:hor([1,-20,90,-140,70],z)/70;l10=lambda t:t-F(1)/2;l20=lambda t:t*t-t+F(1)/6;l30=lambda t:t**3-3*t*t/2+3*t/5-F(1)/20;K0=lambda t:1+12*l10(t)*l10(bbeta)+180*l20(t)*l20(bbeta)+2800*l30(t)*l30(bbeta);cp=ev(CL)(sv)*L0(U)+ev(CK)(sv)*K0(U)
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
 assert n==[2*dg.degree(),5*dg.degree()];print('independent actual zero fifth, two source minors, interpolated V4 at fourth',p,A,Y0,n,flush=True)
if __name__=='__main__':
 import sys
 for p in list(map(int,sys.argv[1:])) or (3121,4919):
  roots=nmod_poly([-6,18,-9,1],p).roots();aa=nmod_poly([2,-4,1],p).roots();assert len(roots)==3 and len(aa)==2
  for a,m in aa:
   for y,u in roots:run(p,int(a),int(y))
   run(p,int(a),None)
