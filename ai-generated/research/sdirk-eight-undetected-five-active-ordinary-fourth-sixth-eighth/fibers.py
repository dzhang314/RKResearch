from legendre import *
from raw import L
from collections import Counter
def redty(z,p,v,s):
 R=nmod_mpoly_ctx.get(('t','y'),p);d={}
 for (iv,iu,g,t,j,y),a in z.to_dict().items():
  assert iu==g==0;k=t,y;d[k]=(d.get(k,0)+int(a.p)*pow(int(a.q),-1,p)*v**iv*s**j)%p
 return R.from_dict(d)
def evv(z,F,W,t):
 w=W.zero();Y0=W.gen()
 for (i,j),a in z.to_dict().items():w+=int(a)*t**i*Y0**j
 return w
def coeffs5(F,W,g,fr,p,v,s):
 a,b=F(2+2*v),F(2-2*v if fr=='star' else 3+4*v);m=F(0) if fr=='star' else F(1+6*v)/2;ha,hb=(a-1)/2,(b-1-m)/2
 x=W.gen();L4=L.leg(g*x)[0];N=(x-a)*(x-b)*(x-s);la=L.ips(x,[a,b],[L4(a)/ha,L4(b)/hb]);laa=L.ips(x,[a,b],[F(1),(hb+m*ha)/hb]);ltt=L.ips(x,[a,b],[(a**3-a**4/4+2*ha)/ha,(b**3-b**4/4+2*hb+m*a**3)/hb])
 l0=L4(s)
 if l0.is_zero():return 'L4'
 t0,t1=L.literal(F,x,[a,b],[ha,hb],s,F(0));alA,alT=t0/l0,t1/l0
 h=L.ips(x,[a,b,s],[ha,hb,F(0)]);xt=L.ips(x,[a,b,s],[a**3,b**3,s**3])
 def row(h0):
  m=L.ord3(x,h0)
  return h0+sum((h[j]*m[j] for j in range(3)),W.zero())-laa*h0-alA*(L4-la*h0),2*h0+x**3-x**4/4+sum((xt[j]*m[j] for j in range(3)),W.zero())-ltt*h0-alT*(L4-la*h0)
 ba,bt=row(F(0));ea,et=row(F(1));ea-=ba;et-=bt;J,rem=divmod(ba*et-bt*ea,N);assert rem.is_zero()
 if any(ea(z).is_zero() and et(z).is_zero() for z in (a,b,s)):return 'repeated'
 if J.degree()!=2:return 'degree'
 if J.gcd(N).degree()!=0:return 'collision-reduction'
 return J,ba,bt,ea,et,ha,hb,alA,alT
def val3(P,p,v,s):
 q=redty(P,p,v,s);return nmod_poly([int(q.to_dict().get((i,0),0)) for i in range(P.degrees()[3]+1)],p)
@lru_cache(None)
def orig(fr,re):return characteristic(fr,re)
def fibers(fr,re,p,v,s0,hook=None,physical=None,compare=None,fifth=None):
 V,H,K=orig(fr,re);hh=val3(H,p,v,s0);KP=redty(K,p,v,s0);base=fq_default_ctx(p,1);W0=fq_default_poly_ctx(base);cnt=Counter();records=[]
 assert monic4fr(p,v,fr)(s0)==0 and (2*v*v-1)%p==0 and hh.degree()==(15 if re=='star' else 30) and hh.gcd(hh.derivative())==1
 if compare is not None:assert compare(fr,re,p,v,s0)==hh/hh.leading_coefficient()
 for ft,e in factors(hh):
  F,W,ip,t=extend(base,W0,W0(list(map(int,ft.coeffs()))));assert e==1;x=W.gen();G=1/(1+t);s=F(s0);k=evv(KP,F,W,t);A=k[3];assert k.degree()==3 and not k(s).is_zero() and not k(t).is_zero() and k.gcd(k.derivative()).degree()==0
  q=k(t-x);n=q.gcd(k(t-2+x) if re=='star' else k(t-2*x));assert n.degree()==(2 if re=='star' else 1) and n.gcd(n.derivative()).degree()==0
  data=coeffs5(F,W,G,fr,p,v,s);assert not isinstance(data,str);J,ba,bt,ea,et,ha,hb,alA,alT=data;cnt['theta']+=ft.degree();assert J.gcd(J.derivative()).degree()==0
  if fifth is not None:fifth(F,W,G,fr,p,v,s,data)
  weight=int((A*J[2]*k(s)*k(t)*(1+t)*W([F(int(i)) for i in hh.derivative().coeffs()])(t)).norm())%p
  for e0 in (F(2+2*v),F(2-2*v if fr=='star' else 3+4*v),s):
   b=ea(e0) if not ea(e0).is_zero() else et(e0);assert not b.is_zero();weight=weight*int(b.norm())%p
  for fu,eu in factors(n):
   U,Z,jp,u=extend(F,W,fu);t0=jp(t);d=2-u if re=='star' else 2*u;z=-jp(k[2]/A)-(t0-u)-(t0-d);kk=1+2*u-u*u;assert eu==1 and not u.is_zero() and not kk.is_zero()
   pe=[jp(s),t0,t0-u,t0-d,z];gap=U(1)
   for a,b in itertools.combinations(pe,2):gap*=a-b
   assert not gap.is_zero() and L.cast(Z,k,jp)(z).is_zero();weight=weight*int((gap*kk).norm())%p;cnt['rear']+=ft.degree()*fu.degree()
   if physical is not None:physical(U,Z,fr,re,p,v,jp(G),pe)
   JJ=L.cast(Z,J,jp)
   for fy,ey in factors(JJ):
    E,Y,sp,y=extend(U,Z,fy);emb=lambda a:sp(jp(a));g=emb(G);z0=sp(z);a,b,ss=E(2+2*v),E(2-2*v if fr=='star' else 3+4*v),emb(s);get=lambda f:L.cast(Y,L.cast(Z,f,jp),sp)(y);pa,pt,la,lt=map(get,(ba,bt,ea,et));assert ey==1 and not (la.is_zero() and lt.is_zero())
    pivot=la if not la.is_zero() else lt;h5=-pa/la if not la.is_zero() else -pt/lt;assert (pa+la*h5).is_zero() and (pt+lt*h5).is_zero()
    nd=[a,b,ss,y];hs=[emb(ha),emb(hb),E(0),h5];ms=L.ord3(z0,E(0));L4=L.leg(g*z0)[0];mat=[[x**i for x in nd]+[ms[i]] for i in range(3)]+[hs+[emb(alA)*L4],[x**3 for x in nd]+[z0**4/4-z0**3+emb(alT)*L4]];de=L.det(E,mat);assert not de.is_zero()
    guard=de*pivot*h5*L4*(y-a)*(y-b)*(y-ss);assert not guard.is_zero();weight=weight*int(guard.norm())%p
    if hook is not None:
     extra=hook(E,Y,fr,p,v,g,nd,hs,z0,emb(alA),emb(alT),t,fu,ft,fy);assert not extra.is_zero();weight=weight*int(extra.norm())%p
    cnt['sixth']+=ft.degree()*fu.degree()*fy.degree()
  assert weight;records.append((ft,weight))
 assert cnt=={'theta':hh.degree(),'rear':30,'sixth':60};print('actual ordinary fourth + active eighth; complete monic θ/rear/fifth and nonzero true sixth witness',fr,re,p,v,s0,hh.degree(),30,60,flush=True);return hh/hh.leading_coefficient(),records
