from rear import *
from itertools import product
from math import prod
from collections import Counter
def ev(P,t):
 r=t*0
 for z in list(P)[::-1]:r=r*t+z
 return r
def det(rows):
 if len(rows)==1:return rows[0][0]
 return sum(((-1)**i*a*det([r[:i]+r[i+1:] for r in rows[1:]]) for i,a in enumerate(rows[0])),rows[0][0]*0)
def ck(p,v,bet,front,rear,debug=False):
 st,ar,aa,bb,cb,sm,pr,bx=source();rr=to1(st if rear else ar,p,bet);assert rr.degree()==(3 if rear else 14) and rr.gcd(rr.derivative()).degree()==0
 A0=(2+2*v)%p;B0=(2-2*v if front else 3+4*v)%p;mm=(0 if front else (1+6*v)*pow(2,-1,p))%p;ah=(A0-1)*pow(2,-1,p)%p;bh=(B0-1-mm)*pow(2,-1,p)%p;l=[1,-20,90,-140,70];ga=[int(t) for t,_ in nmod_poly(l,p).roots() if int(t)!=bet];assert len(ga)==3;cnt=Counter();items=[]
 for f,n in rr.factor()[1]:
  e=f.degree();K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,f.coeffs()))));R=fq_default_poly_ctx(K);G=K.gen() if e>1 else K(-int(f[0]));S=R.gen();B=K(bet);A,B0_,M0,a,b=map(K,(A0,B0,mm,ah,bh));X=1-G;off=K(0)
  def bi(t):
   return sum((K(int(a.p))/int(a.q)*B**i*G**j*S**h for (i,j,h),a in t.to_dict().items()),S*0)
  if rear:tail=R([bi(pr)[0],-bi(sm)[0],K(1)]);assert not bi(bx).is_zero()
  else:
   H=bi(aa);T=bi(bb);u0=H.gcd(T);assert H.degree()==2 and T.degree()==3 and u0.degree()==1;u=-u0[0]/u0[1];c=X-G*u;d=X-2*G*u;tail=(S-c)*(S-d)
   assert not G.is_zero() and not (u*(1+2*u-u*u)*(-2+u+4*u*u-u**3)*(2+3*u-12*u*u+4*u**3)).is_zero()
  cubic,_=divmod(R(l),S-B);assert _.is_zero() and cubic.degree()==3;ca,cc=cubic(G*A),cubic(G*B0_);assert not (G*ca*cc).is_zero();l1=(b/cc-a/ca)/(B0_-A);l0=a/ca-l1*A
  assert not l1.is_zero();prof=ev(cubic.coeffs(),G*S)*(l0+l1*S)
  H4=-(S**3/3-S**2-(A+B0_)*(S*S/2-S)+A*B0_*(S-1))/(-4*K(1)/3+2*(A+B0_)-2*A*B0_)
  ymark=B/G;g4=H4(ymark);cnt['fourth pass',g4.is_zero()]+=e
  D4,r=divmod(prof-H4,(S-A)*(S-B0_));assert D4.degree()==2 and r.is_zero()
  assert not g4.is_zero();val=int(g4.norm())%p
  for fs,ns in D4.factor()[1]:
   ds=fs.degree();assert ns==1
   if ds==1:F=K;Q=R;tr=lambda h:h;slist=[-fs[0]/fs[1]]
   else:
    F=fq_default_ctx(p,e*ds);Q=fq_default_poly_ctx(F);z0=Q(list(map(int,f.coeffs()))).roots()[0][0];tr=lambda h:ev(map(int,h.to_list()),z0);ss=Q([tr(h) for h in fs.coeffs()]).roots();assert len(ss)==ds;slist=[t for t,_ in ss]
   for s in slist:
    Z=Q.gen();gg,za,zb,bbt,xx,mt,h2,h3=map(tr,(G,A,B0_,B,X,M0,a,b));pp=Q([tr(q) for q in prof.coeffs()]);hc=pp(s);tau2=za**3-za**4/4+2*h2;tau3=zb**3-zb**4/4+2*h3+mt*za**3
    def pair(Y,h,sites,hs,two):
     m0=Y-1-2*h;m1=Y*Y/2-Y-2*h;m2=Y**3/3-Y*Y-4*h/3
     if two:t=(zb*m0-m1)/(zb-za);ww=[t,m0-t]
     else:
      ww=[]
      for j,t in enumerate(sites):
       q,r=[a for i,a in enumerate(sites) if i!=j];ww.append((m2-(q+r)*m1+q*r*m0)/((t-q)*(t-r)))
     tt=Y**3-Y**4/4+2*h+sum((t**3*w for t,w in zip(sites,ww)),h*0);at=h+sum((z*w for z,w in zip(hs,ww)),h*0)
     res=lambda z,q,r:h2*h3*(zb-za)*z-h*(q*h3*(zb-Y)+r*h2*(Y-za))
     return res(tt,tau2,tau3),res(at,h2,h3+mt*h2)
    vs,ws=pair(s,hc,[za,zb],[h2,h3],True)
    def rr5(y,h):v0,w0=pair(y,h,[za,zb,s],[h2,h3,hc],False);return vs*w0-ws*v0
    marked=rr5(bbt/gg,F(0));cnt['fifth pass',marked.is_zero()]+=e
    e5=rr5(Z,pp);p2,rest=divmod(e5,(Z-za)*(Z-zb)*(Z-s));assert rest.is_zero() and p2.degree()==2
    g6=(Z-gg*za)*(Z-gg*zb)*(Z-gg*s)*(Z-xx)*Q([tr(t) for t in tail.coeffs()]);L=Q(l);W=Q([sum(L[j]/(j-i) for j in range(i+1,5)) for i in range(4)]);rows=[];rhs=[]
    for t0 in ga:
     t=F(t0);h=g6(t)*W(t);rows.append([h,t*h,t-bbt]);rhs.append(-t*t*h)
    d2=det(rows);cs=[det([[rhs[k] if j==i else el for j,el in enumerate(row)] for k,row in enumerate(rows)]) for i in (0,1)];mixed=cs[0]+cs[1]*gg*Z+d2*gg**2*Z**2;cm=p2.gcd(mixed);cnt['6/7 common',cm.degree(),mixed.degree()]+=e
    assert not marked.is_zero() and (p2.degree(),mixed.degree(),cm.degree())==(2,2,0);ud=(p2[2]*mixed[0]-p2[0]*mixed[2])**2-(p2[2]*mixed[1]-p2[1]*mixed[2])*(p2[1]*mixed[0]-p2[0]*mixed[1]);assert not ud.is_zero();val=val*int((marked*p2[2]*mixed[2]*ud).norm())%p
    if debug:print(e,ds,'fail/guard',g4.is_zero(),marked.is_zero(),cm.degree(),mixed.degree(),flush=True)
  assert val;items.append((f,val))
 expected=3 if rear else 14;assert cnt==Counter({('fourth pass',False):expected,('fifth pass',False):2*expected,('6/7 common',0,2):2*expected});print('true shared Gaussian quintic finite sections',p,v,bet,front,rear,sorted(cnt.items(),key=str),flush=True);return rr,items,cnt
