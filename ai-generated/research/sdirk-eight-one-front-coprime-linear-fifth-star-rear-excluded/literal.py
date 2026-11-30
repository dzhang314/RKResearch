"""Independent literal head and unordered reflected pair; Gauss-root trace, rational 3x3 missing-clock recovery and literal sixth tap determinant."""
from algebra import *
from itertools import combinations
from math import comb
from flint import nmod_mpoly_ctx,nmod_poly
CONT=((20297,(1992,18305)),(20887,(8241,12646)))
def directgeo(p,v,shift):
 C=nmod_mpoly_ctx.get(('T','w'),p);T,g=C.gens();s=T-shift*g;x=1-g;t=1-2*g;y=(3*s-1)*pow(2,-1,p);o=C.constant(0);one=o+1;a=(2+2*v)%p;b=(2-2*v)%p;ha=(a-1)*pow(2,-1,p)%p;hb=(b-1)*pow(2,-1,p)%p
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
  assert int(hh0(j+shift*k,k))==rawE(k,j)
 en=hh0.degrees()[1];assert en==9;el=coeffn(hh0,1,en);assert el.is_constant();hh0*=I(el.leading_coefficient())
 def red(f):
  while f and f.degrees()[1]>=en:
   j=f.degrees()[1];f-=coeffn(f,1,j)*g**(j-en)*hh0
  return f
 def P(*args):return prod_no(args,one,red)
 la=pv(L,g*a);ls=pv(L,g*s);hs=hh(s)
 def div(z,d):u,e=divmod(z,d);assert not e;return u
 q0=div(g*(s*hs*la-a*ha*ls),s-a);q1=div(ha*ls-hs*la,s-a);q=lambda z:q0+q1*z
 def F(u):
  c=x-g*u;d=x-g*(2-u);k=1+2*u-u*u
  return ((2-u)*pv(L,c)*q(d)*q(x)-u*pv(L,d)*q(c)*q(x)+k*(2*u-2)*pv(L,x)*q(c)*q(d))*I(u*(u-1)*(u-2))
 f3,f4=F(3),F(4);f2=(f4-f3)*I(5);n=red(4*f2-f3);d=red(div(f2,g*g));q0,q1=red(q0),red(q1);qt=red(q(t));qx=red(q(x));ga=g*a;gs=red(g*s);gy=red(g*y);even=odd=o
 for j,c in enumerate(L):
  for k in range(j+1):
   if k%2==0:even+=int(c)*comb(j,k)*P(t**(j-k),n**(k//2),d**(2-k//2))
   else:odd+=int(c)*comb(j,k)*P(t**(j-k),n**(k//2),d**(1-k//2))
 ds0=P(d,qt,qt)-P(q1,q1,n);ah=P(even,qt)-P(n,odd,q1);l9=2*P(g,g,d)-n;rx=P(l9,pv(L,x),ds0);rm=P(g,g,qx,ah)
 mL=nmod_poly(L,p);mL=mL/mL.leading_coefficient();Ls=mL.coeffs();W=nmod_poly([sum(Ls[j]*I(j-i) for j in range(i+1,5)) for i in range(4)],p);nodes=sorted(int(a) for a,e in mL.roots());assert len(nodes)==4
 gsval=lambda z:P(z-ga,z-gs,z-gy,z-x,P(d,(z-t)**2)-n)
 GV=[gsval(z) for z in nodes];N=o
 for i,z in enumerate(nodes):
  target=P(P(z-t,rx)+P(x-z,rm),q(z),q(z))*I(W(z)*mL.derivative()(z));N+=P(target,*[GV[k] for k in range(4) if k!=i])
 def norm(f):
  m=hh0.resultant(f,1);return nmod_poly([int(c) for c in [m.to_dict().get((i,0),0) for i in range(1+m.degrees()[0])]],p)
 def ln():return sum((c*P((-q0)**i,q1**(4-i)) for i,c in enumerate(L)),o)
 f=red(N);N0=norm(f);gs0={'diag':g,'qx':qx,'pole':ln()};bad=nmod_poly([1],p)
 for nm,u in gs0.items():bad*=norm(u)
 good=N0
 while (h:=good.gcd(bad)).degree()>0:good=good//h
 good=good/good.leading_coefficient();assert good.degree()==293 and good.gcd(good.derivative())==1 and N0.degree()==717
 return hh0,f,good,(n,d,q0,q1),nodes,shift,gs0
def prod_no(items,one,red=lambda x:x):
 x=one
 for f in items:x=red(x*f)
 return x
def det(M):
 if not M:return 1
 if len(M)==1:return M[0][0]
 return sum(((-1)**j*x*det([r[:j]+r[j+1:] for r in M[1:]]) for j,x in enumerate(M[0])),0*M[0][0])
def control(p,v,shift=5):
 h,f,GG,par,nodes,_,guards=directgeo(p,v,shift);num=0;proof=Counter()
 for ft,j in GG.factor()[1]:
  F=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,ft.coeffs()))));Q=fq_default_poly_ctx(F);Z=Q.gen();zero=F(0);one=F(1);T=F.gen() if ft.degree()>1 else F(-int(ft[0]));N=evM(h,T,Z).gcd(evM(f,T,Z));assert j==N.degree()==1;g=-N[0]/N[1];s=T-shift*g;y=(3*s-1)/2;n,d,q0,q1=[evM(b,T,g) for b in par];omega=n/d;x=1-g;t=1-2*g;A=F(2+2*v);B=F(2-2*v);ha=(A-1)/2;hb=(B-1)/2;L=Q([1,-20,90,-140,70]);ml=L/L[4];W=Q([sum(ml[j]/(j-i) for j in range(i+1,5)) for i in range(4)]);qp=lambda z:q0+q1*z
  D6=(Z-g*A)*(Z-g*s)*(Z-g*y)*(Z-x)*((Z-t)**2-omega);k=2-omega/g**2;lx=L(x)/qp(x);E0=L(t)+L.derivative().derivative()(t)*omega/2+70*omega**2;E1=L.derivative()(t)+L.derivative().derivative().derivative()(t)*omega/6;mean=(qp(t)*E0-q1*omega*E1)/(qp(t)**2-q1*q1*omega);rho=lambda z:(z-t)*k*lx+(x-z)*mean
  vals=[]
  for ell in map(F,nodes):
   w=D6(ell);tar=rho(ell)*qp(ell)**2/W(ell);vals.append([w,ell*w,-tar,-ell**2*w])
  U=None
  for ix in combinations(range(4),3):
   rr=[vals[i] for i in ix];base=[r[:3] for r in rr];dd=det(base)
   if dd.is_zero():continue
   sol=[det([[r[-1] if j==k else r[j] for j in range(3)] for r in rr])/dd for k in range(3)]
   assert all(sum((a*b for a,b in zip(r[:3],sol)),zero)==r[3] for r in vals);U=sol[0]+sol[1]*g*Z+g*g*Z**2;break
  assert U is not None;hs=ha*qp(g*A)*L(g*s)/(L(g*A)*qp(g*s));hy=ha*qp(g*A)*L(g*y)/(L(g*A)*qp(g*y));assert hs==-(s**3/3-s*s-(A+B)*(s*s/2-s)+A*B*(s-1))/(-4*one/3+2*(A+B)-2*A*B);s0=s-1-2*hs;s1=s*s/2-s-2*hs;tA=(B*s0-s1)/(B-A);tB=s0-tA;qT=(A**3-A**4/4+2*ha)/ha;ts=s**3-s**4/4+2*hs+tA*A**3+tB*B**3;as0=hs+tA*ha+tB*hb;hscale=ha*qp(g*A)/L(g*A);xx=[A,B,s,y];yy=[ha,hb,hs,hy];delta=hs*(s-A)
  def literal(z):
   n=qp(g*z);H=hscale*L(g*z);ra=delta+(as0-hs)*(z-A);rt=delta*qT+(ts-hs*qT)*(z-A)
   mm=[delta*(n*(z-1)-2*H),delta*(n*(z*z/2-z)-2*H),delta*(n*(z**3/3-z*z)-4*H/3),delta*n*(z**4/4-z**3)+(rt-2*delta)*H,(ra-delta)*H]
   return det([[XX**i for XX in xx]+[mm[i]] for i in range(4)]+[yy+[mm[4]]])
  pts=list(map(F,range(11,17)));poly=Q([])
  for i,z in enumerate(pts):poly+=literal(z)*prod_no([(Z-v)/(z-v) for j,v in enumerate(pts) if j!=i],Q([1]))
  assert all(poly(F(j))==literal(F(j)) for j in (41,83));R,rem=divmod(poly,(Z-A)*(Z-s)*(Z-y));assert poly.degree()==5 and rem.is_zero() and R.gcd(U)==1 and poly.gcd(U)==1;num+=ft.degree()
 # Check every direct forbidden section under this independently tilted projection.
 bad=h.resultant(f,1);D=bad.to_dict();B0=nmod_poly([int(D.get((i,0),0)) for i in range(1+bad.degrees()[0])],p);B0=B0//GG
 for ft,e in B0.factor()[1]:
  K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,ft.coeffs()))));Q=fq_default_poly_ctx(K);Z=Q.gen();T=K.gen() if ft.degree()>1 else K(-int(ft[0]));M=evM(h,T,Z);G=evM(f,T,Z);W=M.gcd(G);assert W.degree()==1;g=-W[0]/W[1];assert not M.derivative()(g).is_zero()
  for nm in ('diag','pole','qx'):
   if M.gcd(evM(guards[nm],T,Z))==W:proof[nm]+=ft.degree();break
  else:assert False
 assert num==293 and sorted(proof.values())==[5,37,148];print('independent literal Gauss trace, all four Cramer equations, true 5x5 sixth tap determinant, and direct forbidden fibers',p,v,shift,num,sorted(proof.items()),flush=True)
if __name__=='__main__':
 for p,vs in CONT:
  for v in vs:control(p,v)
