"""Independent fourth-clock (not diagonal) projection, interpolation of actual fifth rows, four Gaussian evaluations, Cramer and true 5x5 tap determinant."""
from flint import nmod_poly,nmod_mpoly_ctx,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from itertools import combinations
from math import prod
def polval(a,z):
 out=z*0
 for x in list(a)[::-1]:out=out*z+x
 return out
def prod_no(z,unit):return prod(z,start=unit)
def det(M):
 if len(M)==1:return M[0][0]
 return sum(((-1)**j*x*det([r[:j]+r[j+1:] for r in M[1:]]) for j,x in enumerate(M[0])),0*M[0][0])
def src(p,v):
 C=nmod_mpoly_ctx.get(('u','s','g'),p);u,s,g=C.gens();a=(2+2*v)%p;b=(2-2*v)%p;ha=(a-1)*pow(2,-1,p)%p;hb=(b-1)*pow(2,-1,p)%p;one=C.constant(1);o=one-1
 I=lambda n:pow(int(n)%p,-1,p);L=[1,-20,90,-140,70];pv=polval
 def die(z,H):
  return (z**3*I(3)-z*z-4*I(3)*H-(a+b)*(z*z*I(2)-z-2*H)+a*b*(z-1-2*H))
 def hh(z):return -die(z,0)*I(-4*I(3)+2*(a+b)-2*a*b)
 def rawE(ga,u):
  yy=(3*u-1)*I(2)%p;hs=hh(u)%p;delta=hs*(u-a)%p;D0=hh(0);s0=u-1-2*hs;s1=u*u*I(2)-u-2*hs;z0=(b*s0-s1)*I(b-a)%p;z1=(s0-z0)%p
  qt=(a**3-a**4*I(4)+2*ha)*I(ha)%p;rs=u**3-u**4*I(4)+2*hs+z0*a**3+z1*b**3;rt=delta*qt+(rs-hs*qt)*(yy-a);ra=delta+(ha*z0+hb*z1)*(yy-a)
  def reads(j):
   mm=[yy-1-2*j,yy*yy*I(2)-yy-2*j,yy**3*I(3)-yy*yy-4*I(3)*j];xs=[a,b,u];ts=[]
   for k,z in enumerate(xs):
    w,h=[e for i,e in enumerate(xs) if i!=k];ts.append((mm[2]-(w+h)*mm[1]+w*h*mm[0])*I((z-w)*(z-h))%p)
   return ((delta*(yy**3-yy**4*I(4)+2*j+sum(z**3*vv for z,vv in zip(xs,ts)))-rt*j)%p,(delta*(j+sum(z*vv for z,vv in zip((ha,hb,hs),ts)))-ra*j)%p)
  q=(u-yy)*hs*pv(L,ga*a)+(yy-a)*ha*pv(L,ga*u);N=delta*ha*pv(L,ga*yy);den=delta*(yy-a)*(yy-u)*(u-a)%p
  R=[]
  for u0,u1 in zip(reads(0),reads(1)):R.append((u0*q+(u1-u0)*N)*I(den)%p)
  assert R[0]==R[1];return R[0]
 G=list(range(11,16));S=[i for i in range(53,81) if (i-b)*(i-a)*hh(i)*(3*i-1-2*a)*(i-1)%p][:6];assert len(S)==6
 def bases(X,points):return [prod_no([((X-j)*I(i-j)) for j in points if i!=j],one) for i in points]
 gb,sb=bases(g,G),bases(s,S);hh0=sum((rawE(i,j)*u*z for i,u in zip(G,gb) for j,z in zip(S,sb)),o)
 for j,k in ((31,101),(117,95),(239,159)):
  assert int(hh0(0,j,k))==rawE(k,j)

 x=1-g;c=x-g*u;d=x-2*g*u;y=(3*s-1)*I(2);k=1+2*u-u*u;H=-2+u+4*u*u-u**3;J=4*u**3-12*u*u+3*u+2;E=hh0
 def div(a,b):q,r=divmod(a,b);assert not r;return q
 q0=div(g*(s*hh(s)*pv(L,g*a)-a*ha*pv(L,g*s)),s-a);q1=div(ha*pv(L,g*s)-hh(s)*pv(L,g*a),s-a);q=lambda z:q0+q1*z;leg=lambda z:pv(L,z)
 T=div(H*leg(d)*q(c)*q(x)+2*J*leg(c)*q(d)*q(x)-k*J*leg(x)*q(c)*q(d),u*u)
 ml=nmod_poly(L,p);ml=ml/ml.leading_coefficient();els=sorted(int(z) for z,e in ml.roots());assert len(els)==4;W=nmod_poly([sum(int(ml[j])*I(j-i) for j in range(i+1,5)) for i in range(4)],p);G=[]
 for z in els:G.append(prod_no([z-r for r in [g*a,g*s,g*y,x,c,d]],one))
 F=o
 for i,z in enumerate(els):
  rho=(z-c)*k*leg(x)*q(c)+(x-z)*leg(c)*q(x);F+=rho*q(z)**2*I(int(W(z))*int(ml.derivative()(z)))*prod_no([x for j,x in enumerate(G) if j!=i],one)
 F=div(div(F,u),leg(x));R=T.resultant(F,0);c2=nmod_mpoly_ctx.get(('s','g'),p);collapse=lambda f:c2.from_dict({(i,j):int(w) for (u,i,j),w in f.to_dict().items()});rr,ee=collapse(R),collapse(E);un=lambda r:nmod_poly([int(r.to_dict().get((i,0),0)) for i in range(r.degrees()[0]+1)],p);norm=lambda z:un(ee.resultant(z,1));full=norm(rr);good=full;pole=sum((a*(-q0)**i*q1**(4-i) for i,a in enumerate(L)),o)
 for t in (g,pole,q(x)):
  u0=norm(collapse(t))
  while (a:=good.gcd(u0)).degree()>0:good=good//a
 good=good/good.leading_coefficient();assert good.degree()==1003 and good.gcd(good.derivative())==1
 return [E,T,F,R,q0,q1],good,els,full.degree()
def pack(f,p):
 # The coefficient blocks use the fourth clock as the base coordinate, independently of the primary diagonal fibers.
 d=f.to_dict();rows=[[[] for j in range(f.degrees()[2]+1)] for i in range(f.degrees()[0]+1)]
 for (k,i,j),w in d.items():
  while len(rows[k][j])<=i:rows[k][j].append(0)
  rows[k][j][i]=int(w)
 return [[nmod_poly(q,p) for q in row] for row in rows]
def ctrl(p,v):
 src0,G,els,deg=src(p,v);ep,tp,fp,rp,a0,a1=[pack(f,p) for f in src0];num=0
 for ft,e0 in G.factor()[1]:
  B=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,ft.coeffs()))));Q=fq_default_poly_ctx(B);Z=Q.gen();s=B.gen() if ft.degree()>1 else B(-int(ft[0]));zero=B(0);one=B(1);a,b=B(2+2*v),B(2-2*v);ha=(a-1)/2;hb=(b-1)/2
  freeze=lambda rows:[[B([int(x) for x in (h%ft).coeffs()]) for h in row] for row in rows];ev=lambda z:Q(freeze(z)[0]);ee,rr=ev(ep),ev(rp);D=ee.gcd(rr);assert D.degree()==1;g=-D[0]/D[1];eu=lambda z:Q([Q(q)(g) for q in freeze(z)]);T,F=eu(tp),eu(fp);dw=T.gcd(F);assert dw.degree()==1;u=-dw[0]/dw[1];q0=eu(a0)[0];q1=eu(a1)[0];qp=lambda z:q0+q1*z;y=(3*s-1)/2;x=1-g;c=x-g*u;d=x-2*g*u;k=1+2*u-u*u
  L=Q([1,-20,90,-140,70]);ml=L/L[4];W=Q([sum(ml[j]/(j-i) for j in range(i+1,5)) for i in range(4)]);hh=lambda z:L(z)/qp(z);H=-2+u+4*u*u-u**3;J=4*u**3-12*u*u+3*u+2;assert (H*hh(d)+2*J*hh(c)-k*J*hh(x)).is_zero();D6=(Z-g*a)*(Z-g*s)*(Z-g*y)*(Z-x)*(Z-c)*(Z-d);rho=lambda z:(z-c)*k*hh(x)+(x-z)*hh(c)
  vals=[]
  for z in map(B,els):
   ww=D6(z);vals.append([ww,z*ww,-rho(z)*qp(z)**2/W(z),-z*z*ww])
  U=None
  for ix in combinations(range(4),3):
   rs=[vals[i] for i in ix];K0=[r[:3] for r in rs];dd=det(K0)
   if dd.is_zero():continue
   so=[det([[r[-1] if j==k else r[j] for j in range(3)] for r in rs])/dd for k in range(3)]
   assert all(sum((a*b for a,b in zip(r[:3],so)),zero)==r[3] for r in vals);U=so[0]+so[1]*g*Z+g*g*Z**2;break
  assert U is not None;hs=ha*qp(g*a)*L(g*s)/(L(g*a)*qp(g*s));hy=ha*qp(g*a)*L(g*y)/(L(g*a)*qp(g*y));assert hs==-(s**3/3-s*s-(a+b)*(s*s/2-s)+a*b*(s-1))/(-4*one/3+2*(a+b)-2*a*b);s0=s-1-2*hs;s1=s*s/2-s-2*hs;tA=(b*s0-s1)/(b-a);tB=s0-tA;qT=(a**3-a**4/4+2*ha)/ha;ts=s**3-s**4/4+2*hs+tA*a**3+tB*b**3;av=hs+tA*ha+tB*hb;hscale=ha*qp(g*a)/L(g*a);xx=[a,b,s,y];yy=[ha,hb,hs,hy];delta=hs*(s-a)
  def actual(z):
   n=qp(g*z);h=hscale*L(g*z);va=delta+(av-hs)*(z-a);vt=delta*qT+(ts-hs*qT)*(z-a)
   m=[delta*(n*(z-1)-2*h),delta*(n*(z*z/2-z)-2*h),delta*(n*(z**3/3-z*z)-4*h/3),delta*n*(z**4/4-z**3)+(vt-2*delta)*h,(va-delta)*h]
   return det([[u**i for u in xx]+[m[i]] for i in range(4)]+[yy+[m[4]]])
  pts=list(map(B,range(11,17)));pol=Q([])
  for i,z in enumerate(pts):pol+=actual(z)*prod_no([(Z-u)/(z-u) for j,u in enumerate(pts) if j!=i],Q([1]))
  assert all(pol(B(j))==actual(B(j)) for j in (41,83));cut,rem=divmod(pol,(Z-a)*(Z-s)*(Z-y));assert pol.degree()==5 and rem.is_zero() and cut.gcd(U)==1 and pol.gcd(U)==1;num+=ft.degree()
 assert num==1003;print('independent fourth-clock projection, raw fifth calibration, arithmetic rear and genuine sixth determinant',p,v,deg,num,flush=True)
if __name__=='__main__':
 for p,vs in ((20297,(1992,18305)),(20887,(8241,12646))):
  for v in vs:ctrl(p,v)
