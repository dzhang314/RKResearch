from original import original
from heads import par
from flint import nmod_poly,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from math import prod
from itertools import product
from collections import Counter
def hor(cs,z):
 t=z*0
 for c in list(cs)[::-1]:t=t*z+c
 return t
def mod(f,p,v,s):
 dd={}
 for (i,j,k,t),a in f.to_dict().items():dd[i,j]=(dd.get((i,j),0)+int(a.p)*pow(int(a.q),-1,p)*pow(v,t,p)*pow(s,k,p))%p
 return [nmod_poly([dd.get((i,j),0) for i in range(f.degrees()[0]+1)],p) for j in range(f.degrees()[1]+1)]
def extend(F,Q,p,fac):
 d=fac.degree()
 if d==1:return F,Q,lambda z:z,-fac[0]/fac[1]
 K=fq_default_ctx(p,F.degree()*d);R=fq_default_poly_ctx(K);b=R(list(map(int,F.modulus().coeffs()))).roots()[0][0];tr=lambda z:hor(list(map(int,z.to_list())),b);oo=R([tr(z) for z in fac.coeffs()]).roots();assert len(oo)==d;return K,R,tr,oo[0][0]
def ck(p,v,st,s,re,debug=False):
 a0,ft,fa,cl0,ck0=original(st);f0,xt,xa,hl,hk=map(lambda z:mod(z,p,v,s),(a0,ft,fa,cl0,ck0));f0,hl,hk=f0[0],hl[0],hk[0];assert hl.gcd(hk)==1 and f0.degree()==30;dc=f0.gcd(f0.derivative()).degree();assert dc==0,(p,v,st,s,dc)
 A,B,m,a,b,h4=par(p,v,st);L0=[1,-20,90,-140,70];cnt=Counter();items=[]
 for fg,ng in f0.factor()[1]:
  dg=fg.degree();F=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,fg.coeffs()))));R=fq_default_poly_ctx(F);g=F.gen() if dg>1 else F(-int(fg[0]));U=R.gen();beta=g*s;x=1-g
  zv=lambda z:hor(list(map(int,z.coeffs())),g);pt=R([zv(z) for z in xt]);pa=R([zv(z) for z in xa]);yy=pt.gcd(pa);cnt['early',pt.degree(),pa.degree(),yy.degree()]+=dg
  L=lambda z:hor(L0,z)/70;l1=lambda z:z-F(1)/2;l2=lambda z:z*z-z+F(1)/6;l3=lambda z:z**3-3*z*z/2+3*z/5-F(1)/20
  K0=lambda z:1+12*l1(z)*l1(beta)+180*l2(z)*l2(beta)+2800*l3(z)*l3(beta)
  delta=L(g*A)*K0(g*B)-L(g*B)*K0(g*A);cl=zv(hl);km=zv(hk);C=cl*L(U)+km*K0(U);assert not (g*L(beta)*delta*cl*km*C(beta)).is_zero()
  assert (pt.degree(),pa.degree(),yy.degree())==(3,3,1);witness=1
  c=x-g*U;dd=x-g*(2-U if re else 2*U);k=1+2*U-U**2
  if re:
   sigma=2*(x-g);pi=x*x+x*sigma+sigma*sigma+(C[3]*(x+sigma)+C[2]+C(x)/(g*g))/C[4];qu=U*U-2*U+(x*x-sigma*x+pi)/(g*g)
  else:
   H=-2+U+4*U**2-U**3;J=2+3*U-12*U**2+4*U**3
   q0=H*hor(C.coeffs(),dd)+2*J*hor(C.coeffs(),c)-k*J*C(x);qu,r=divmod(q0,U*U);assert r.is_zero() and qu.degree()==5
  for fu,nu in qu.factor()[1]:
   du=fu.degree();K,P,tr,u=extend(F,R,p,fu);gg,bbeta,xx=map(tr,(g,beta,x));fp=P([tr(z) for z in C.coeffs()]);zy=P.gen();cc=xx-gg*u;dd=xx-gg*(2-u if re else 2*u);kk=1+2*u-u*u;H=-2+u+4*u*u-u**3;J=2+3*u-12*u*u+4*u**3
   rn=(kk*(zy-cc)*fp(xx)+(xx-zy)*fp(cc));rd=kk*(xx-cc);sites=[gg*A,gg*B,xx,cc,dd];v0=prod((z-t for i,t in enumerate(sites) for z in sites[i+1:]),start=K(1));guard=rd*v0*prod((z-bbeta for z in sites),start=K(1))*(kk if re else H*J)
   cnt['rear local',nu,guard.is_zero()]+=dg*du
   assert nu==1 and not guard.is_zero()
   l=hor(L0,zy)/70;rat=[rn(z)/(rd*fp(z)) for z in sites[:2]]+[K(1),1/kk,1/kk if re else -H/(kk*J)]
   V=P.zero()
   for t,z in zip(sites,rat):V+=z*(t-bbeta)*l(t)*prod(((zy-c)/(t-c) for c in sites if c!=t),start=P.one())
   G5=prod((zy-z for z in sites),start=P.one());D8=fp*V-rn/rd*(zy-bbeta)*l;Q3,re0=divmod(D8,G5);assert re0.is_zero();H5=hor(Q3.coeffs(),gg*zy);dy=P([tr(z) for z in yy.coeffs()]);res=dy.gcd(H5)
   cnt['complete',Q3.degree(),dy.degree(),res.degree()]+=dg*du
   assert (Q3.degree(),dy.degree(),res.degree())==(3,1,0);z0=H5(-dy[0]/dy[1])*H5[3]*guard;assert not z0.is_zero();witness=witness*int(z0.norm())%p
   if debug and res.degree()>0:print('issue',p,v,st,s,re,fg,fu,res,flush=True)
  assert witness;items.append((fg,witness))
 n=60 if re else 150;assert cnt==Counter({('early',3,3,1):30,('rear local',1,False):n,('complete',3,1,0):n});print('true marked fourth, both literal fifth rows and finite rear wing',p,v,st,s,re,sorted(cnt.items(),key=str),flush=True);return f0,items
