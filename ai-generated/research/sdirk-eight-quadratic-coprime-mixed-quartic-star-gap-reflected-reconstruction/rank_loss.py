from fibers import *
from sympy import sqrt_mod
def interpol(P,xs,vals):
 X=P.gen();f=P.zero();d=P.one()
 for i,z in zip(xs,vals):f+=d*((z-f(i))/d(i));d*=X-i
 return f
def padres(f,g,m,n,K):
 df,dg=f.degree(),g.degree()
 if f.is_zero() or g.is_zero() or (df<m and dg<n):return K.zero()
 return fqres(K,f,g)*((-1)**(n*(m-df))*g.leading_coefficient()**(m-df) if df<m else f.leading_coefficient()**(n-dg))
def fixed_inputs(n,old,p,V):
 nc=fmpz_mod_poly_ctx(p);nn=M([int(a) for a in n.coeffs()],p);assert nn.degree()==n.degree()
 mt=M([int(a.p)*pow(int(a.q),-1,p)%p for a in old.coeffs()],p);A,B,H,C,L,Y,E,D,e,z,TC,TL,FC,FL,S,T,bs=head();raw=[modp(q,p,V) for q in (A,B,H,C,L,Y,e,z,TC,TL)]
 for sf,ii in nn.factor()[1]:
  K=fq_default_ctx(modulus=nc([int(z) for z in sf.coeffs()]));P=fq_default_poly_ctx(K);X=P.gen();er=lambda a:K([int(z) for z in (a%sf).coeffs()]);ss=er(M([0,1],p));tt=er(mt);Q=[]
  for r in raw:
   dd={i:P([er(x) for x in cc])(tt) for i,cc in r.items()};Q.append(P([dd.get(i,K.zero()) for i in range(max(dd)+1)]))
  yield sf,K,P,ss,tt,Q
def gcd_parent(P,K,fr,site,ss,tt,items,p,jrot):
 A0,B0,H,C,L,Y0,es,zs,TC,TL=items;A,B,Y=A0[0],B0[0],Y0[0];e,z=es[0],zs[0];X=P.gen();ear=[A,B,ss,Y];zz=(ear[site-2] if site<=5 else tt);pegs=([i for i in ear if i!=zz]+[tt] if site<=5 else ear);assert len({str(x) for x in ear+[tt]})==5
 node=P.one()
 for i in pegs:node*=X-i
 def stage(a,b,extras=False):
  S=a*C+b*L;T=a*TC+b*TL;sv=[S(j) for j in pegs];sp=K.one()
  for h in sv:sp*=h
  base=T*T*L;R=P.zero()
  for i,j in enumerate(pegs):
   pr=K.one()
   for h,w in enumerate(sv):
    if h!=i:pr*=w
   cardinal=node//(X-j);R-=pr*base(j)/cardinal(j)*cardinal
  w,rem=divmod(sp*base+S*R,node);assert not rem
  u=X;k=1+2*u-u*u;c=tt-u;d=tt-2+u if fr=='r' else tt-2*u
  if site<=5:
   f,rem=divmod((tt-zz)*S(c)*T(tt)-k*(c-zz)*S(tt)*T(c),u);assert not rem
  if fr=='r':q,rem=divmod((2-u)*S(c)*T(d)*T(tt)-u*S(d)*T(c)*T(tt)+(2*u-2)*k*S(tt)*T(c)*T(d),u*(u-1)*(u-2));db=4
  else:q,rem=divmod((-2+u+4*u*u-u**3)*S(d)*T(c)*T(tt)+2*(2+3*u-12*u*u+4*u**3)*S(c)*T(d)*T(tt)-k*(2+3*u-12*u*u+4*u**3)*S(tt)*T(c)*T(d),u*u);db=7
  assert not rem
  if site>5:return [w(tt),padres(w(c),q,4,db,K),padres(w(d),q,4,db,K)]
  return [padres(f,q,4,db,K),padres(f,w(c),4,4,K),padres(f,w(d),4,4,K)]
 db=4 if fr=='r' else 7;degrees=([2*db+12,32,32] if site<=5 else [6,6*db+12,6*db+12]);m=max(degrees);samples=[K(j) for j in range(m+2)];vlist=[stage(1+jrot*q,q) for q in samples];ff=[interpol(P,samples[:-1],vals[:-1]) for vals in zip(*vlist)];at_inf=stage(K(jrot),K.one());assert all(q(samples[-1])==z and q.degree()<=d and q[d]==v for q,z,d,v in zip(ff,vlist[-1],degrees,at_inf));assert any(z!=K.zero() for z in at_inf)
 # Genuine original projective base divisors: at each paid ordinary peg S=T=0, or at an affine T leading loss.
 paid=[i for i in pegs if i in [A,B,ss] or (i==Y and e!=K.zero() and z!=K.zero())]
 masks=[P([C(i),jrot*C(i)+L(i)]) for i in paid]+([P([TC[2],jrot*TC[2]+TL[2]])] if site<=5 else [])
 assert all(q.degree()==1 for q in masks);assert all(a.gcd(b).degree()==0 for j,a in enumerate(masks) for b in masks[j+1:]);assert all(tt-i not in [K(0),K(1),K(2)] for i in paid)
 dp=P.one()
 for q in masks:dp*=q
 qs=[]
 for q in ff:
  qu,r=divmod(q,dp);assert not r;qs.append(qu)
 h=qs[0]
 for q in qs[1:]:h=h.gcd(q)
 assert not h.degree(),(p,site,fr,jrot,[q.degree() for q in ff],h.degree());return joint(K,next(q for q in qs if q.degree()>0),qs,p)
def rankrows(p,frs=('r',)):
 hs,zz,roots=exceptional();data=[]
 for k,(n,tt,j) in enumerate(roots):
  for V in (int(sqrt_mod(2,p)),-int(sqrt_mod(2,p))):
   for fr in frs:
    for site in (2,3,4,5,6):
     if site==6 and j==0:
      for sf,K,P,s,t,it in fixed_inputs(n,tt,p,V):assert it[7][0]!=K.zero() and it[6][0]!=K.zero() and it[9][2]==K.zero()
      print('complete affine-quartic-companion middle source exit',p,V,n.degree(),flush=True);continue
     vals=[]
     for sf,K,P,s,t,items in fixed_inputs(n,tt,p,V):vals.append((sf,gcd_parent(P,K,fr,site,s,t,items,p,1)))
     tag='Rank'+str(k)+'S'+str(site)+fr+('P' if V>=0 else 'M');data.append((tag,*crt(n,vals,p)));print('true original rank-loss shape all residuals',p,V,site,fr,n.degree(),len(vals),flush=True)
 return data
if __name__=='__main__':
 for p in (1129,3001):print('complete reflected rank-loss units',p,len(rankrows(p)),flush=True)
