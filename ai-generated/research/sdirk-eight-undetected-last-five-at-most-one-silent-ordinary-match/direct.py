"""Independent literal strict fourth/fifth/sixth interpolation, division-free terminal cardinals, different T tilt and different primes."""
from descend import *
from uncal import head
def independent(F,Y,p,v,fr,re,ps,g,w,ns,rh,k0,forms,term):
 a,b,s,y=ns;ha,hb,hs,h0=rh;o=F(0);one=F(1);X=Y.gen();z=ps[0];fa,fb,aa,bb,cc,dd,t0,t1=forms
 # Direct monic ordinary quintic: all three required masked moments using actual physical abscissae.
 ph=[g*e for e in ps];Om=L.prod(Y.one(),[X-e for e in ph]);I=lambda P:sum((d/(j+1) for j,d in enumerate(P.coeffs())),o)
 assert all(I(Om*X**j).is_zero() for j in range(3));N=L.prod(Y.one(),[X-e for e in ph[2:]]);mm=[I(N*X**j) for j in range(5)];assert not (mm[0]*mm[2]-mm[1]**2).is_zero();assert all(mm[j+2]-(ph[0]+ph[1])*mm[j+1]+ph[0]*ph[1]*mm[j]==0 for j in range(3))
 L4,ell,la,lt=head(F,Y,fr,v,g,[a,b],[ha,hb],o,o)
 def err(t,h):
  a0,a1,a2=L.ord3(t,h);return a2-(a+b)*a1+a*b*a0
 H=lambda t:-err(t,o)/(err(o,one)-err(o,o));assert H(s)==hs and H(y)==h0
 anchors=[];vals=[]
 for i in range(29):
  n=F(i);E2=(n-a)*(n-b)
  if E2.is_zero():continue
  hn=H(n);cal=L4(n)-ell(n)*hn
  if cal.is_zero():continue
  dim=cal/E2;pA,pT=L.literal(F,X,[a,b],[ha,hb],n,hn);alA=(pA-la(n)*hn)/cal;alT=(pT-lt(n)*hn)/cal;es=[a,b,n];hm=[ha,hb,hn];N3=lambda t:(t-a)*(t-b)*(t-n)
  def two(t,rho):
   hh=H(t)+rho*N3(t);A,T=L.literal(F,X,es,hm,t,hh);return [dim*(j-l(t)*hh-alpha*(L4(t)-ell(t)*hh))/N3(t) for j,l,alpha in ((A,la,alA),(T,lt,alT))]
  targets=[F(j) for j in range(9,24) if F(j) not in es][:3];cont=[]
  for r in (o,one):
   mat=[two(i,r) for i in targets];fs=[L.ips(X,targets[:2],[M[j] for M in mat[:2]]) for j in range(2)];assert all(q(targets[2])==mat[2][j] for j,q in enumerate(fs));cont.append([q(y) for q in fs])
  ee=es+[targets[0]];M=L.ord3(z,o)+[z**4/4-z**3+alT*L4(z)];taps=[]
  for e in ee:
   q=L.prod(Y.one(),[(X-j)/(e-j) for j in ee if j!=e]);taps.append(sum((d*t for d,t in zip(q.coeffs(),M)),o))
  read=lambda rho:dim*(sum((j*h for j,h in zip(taps,hm+[H(ee[-1])+rho*N3(ee[-1])])),o)-alA*L4(z))
  f0=read(o);a0,t0dir=cont[0];a1,t1dir=cont[1];vals.append((f0,read(one)-f0,a1-a0,t1dir-t0dir,a0,t0dir));anchors.append(n)
  if len(anchors)==6:break
 assert len(anchors)==6
 for j,v0 in enumerate((fa,fb,aa,bb,cc,dd)):
  poly=L.ips(X,anchors[:4],[r[j] for r in vals[:4]]);assert all(poly(h)==r[j] for h,r in zip(anchors[4:],vals[4:])) and poly(s)==v0
 # Different unnormalized cardinal: integrate factored physical polynomials with the three terminal labels preserved, even if two reductions collide.
 cs=[L.prod(Y.one(),[g*X-u for j,u in enumerate(ph) if j!=i])/g**4 for i in (3,4)];bs=[sum((a/(g**j*(j+1)) for j,a in enumerate(q.coeffs())),o) for q in cs];new=bs[1]*cs[0]-k0*bs[0]*cs[1];assert new==term
 def incidence(hy):
  hs=[ha,hb,H(s),hy];w=[]
  for i in range(4):
   rest=[j for j in range(4) if j!=i];w.append((-1)**(i+3)*L.prod(one,[hs[j] for j in rest]+[ns[bb]-ns[aa] for aa,bb in itertools.combinations(rest,2)]))
  return sum((c*new(n) for c,n in zip(w,ns)),o)
 assert incidence(H(y))==t0 and incidence(H(y)+(y-a)*(y-b)*(y-s))==t0+t1
if __name__=='__main__':
 for p,vs in CPL:
  for v,fr,re in itertools.product(vs,('star','arithmetic'),('star','arithmetic')):test(fr,re,p,v,5,independent)
