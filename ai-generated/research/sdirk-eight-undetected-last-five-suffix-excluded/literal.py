"""Independent split-plane regeneration from strictly chronological taps, Legendre determinant and literal monic-tail cardinal moments."""
from places import *
from math import comb
from uncal import head
def fitted(p,v,fr):
 F=fq_default_ctx(p,1);Y=fq_default_poly_ctx(F);X=Y.gen();o=F(0);one=F(1);a=F(2+2*v);b=F(2-2*v if fr=='star' else 3+4*v);m=o if fr=='star' else F(1+6*v)/2;ha=(a-1)/2;hb=(b-1-m)/2
 def die(n,h):
  u,v,w=L.ord3(n,h);return w-(a+b)*v+a*b*u
 def h4(n):return -die(n,o)/(die(o,one)-die(o,o))
 def pair(g,s,y):
  z=h4(s);E2=(s-a)*(s-b);N3=(y-a)*(y-b)*(y-s)
  L4,l,la,lt=head(F,Y,fr,v,g,[a,b],[ha,hb],o,o);D=(L4(s)-l(s)*z)/E2
  if D.is_zero() or N3.is_zero():return None
  A,T=L.literal(F,X,[a,b],[ha,hb],s,z);A=(A-la(s)*z)/(E2*D);T=(T-lt(s)*z)/(E2*D)
  def read(r):
   j=h4(y)+r*N3;aa,tt=L.literal(F,X,[a,b,s],[ha,hb,z],y,j);return D*(aa-la(y)*j-A*(L4(y)-l(y)*j))/N3,D*(tt-lt(y)*j-T*(L4(y)-l(y)*j))/N3
  e,h=read(o);f,k=read(one);return D,e,h,f-e,k-h
 sd=[i for i in range(31,73) if F(i) not in (a,b)][:4];yy=[i for i in range(91,115) if F(i) not in (a,b)][:2];gd=[i for i in range(2,52) if all(pair(F(i),F(j),F(yy[0])) is not None for j in sd)][:5];assert len(gd)==5
 C=nmod_mpoly_ctx.get(('g','s','y'),p);coords=C.gens();gr=(gd,sd,yy)
 def bases(j):
  return [L.prod(C.constant(1),[(coords[j]-k)*pow(c-k,-1,p) for k in gr[j] if c!=k]) for c in gr[j]]
 bs=[bases(j) for j in range(3)];out=[C.constant(0) for _ in range(5)]
 for ix in itertools.product(range(5),range(4),range(2)):
  z=pair(*[F(gr[j][i]) for j,i in enumerate(ix)]);b0=L.prod(C.constant(1),[bs[j][i] for j,i in enumerate(ix)])
  for n,e in enumerate(z):out[n]+=int(e)*b0
 for data in ((101,77,141),(83,21,65),(117,27,126)):
  p0=pair(*map(F,data));assert [int(j) for j in p0]==[int(z(*data)) for z in out]
 dp,pa,pt,ea,et=out;Q5,rem=divmod(pa*et-pt*ea,dp);assert not rem and Q5.degrees()==(4,2,2)
 hc=L.ips(X,[F(i) for i in range(4)],[h4(F(i)) for i in range(4)]);assert hc.degree()==3 and hc(a)==ha and hc(b)==hb;return [int(e) for e in hc.coeffs()],Q5,ea,pa
def direct_pieces(fr,re,p,v,sh):
 hc,Q5,ea,pa=fitted(p,v,fr);C=nmod_mpoly_ctx.get(('T','w','s','y'),p);T,w,s,y=C.gens();g=T-sh*w;o=C.constant(0);one=C.constant(1);tr=lambda f:sum((int(co)*g**i*s**j*y**k for (i,j,k),co in f.to_dict().items()),o);phi=lambda t:sum((c*t**i for i,c in enumerate(hc)),o);a=(2+2*v)%p;b=(2-2*v if fr=='star' else 3+4*v)%p;m=0 if fr=='star' else (1+6*v)*pow(2,-1,p)%p;ha=(a-1)*pow(2,-1,p)%p;hb=(b-1-m)*pow(2,-1,p)%p;ta,tb=g*a,g*b
 ts=[1-g-(2*g-w if re=='star' else 2*w),1-g-w,1-g];K9=g*g+2*w*g-w*w
 if re=='star':K8=K9;K10=g*g
 else:
  J=-2*g**3+w*g*g+4*w*w*g-w**3;mid=2*g*w*(3*w-2*g);K8=(g*g+4*g*w-4*w*w)*J+2*g*w*mid;K9=K9*J;K10=g*g*J
 def msk(xs):
  cs=[one]
  for x in xs:cs=[(cs[j-1] if j else o)-(cs[j] if j<len(cs) else o)*x for j in range(len(cs)+1)]
  return cs
 def moment(cs,j):return sum((c*pow(i+j+1,-1,p) for i,c in enumerate(cs)),o)
 z=msk(ts);mm=[moment(z,j) for j in range(5)];a0,a1,a2,a3,a4=mm
 def det(M):
  return sum(((-1)**sum(per[i]>per[j] for i,j in itertools.combinations(range(len(M)),2))*L.prod(one,[M[i][per[i]] for i in range(len(M))]) for per in itertools.permutations(range(len(M)))),o)
 D=det([[a0,a1],[a1,a2]]);n1=det([[a1,a0],[a3,a2]]);n0=det([[a1,a2],[a2,a3]]);U=lambda X:n0+n1*X+D*X*X;h0=det([[mm[i+j] for j in range(3)] for i in range(3)]);vol=L.prod(one,[ts[j]-ts[i] for i,j in itertools.combinations(range(3),2)])
 Lg=lambda i,X:sum(((-1)**(i-j)*comb(i,j)*comb(i+j,j)*pow(comb(2*i,i),-1,p)*X**j for j in range(i+1)),o);oh,rem=divmod(det([[Lg(i,e) for i in (3,4,5)] for e in ts]),vol);assert not rem;mono=lambda q:q*pow(int(coeff(q,1,9).leading_coefficient()),-1,p);h=mono(oh);assert h==mono(h0)
 weights=[]
 for j,c in enumerate(ts):
  others=[i for i in range(3) if i!=j];i,k=others;pp=msk([ts[i],ts[k]]);m0=sum((e*f*pow(a+b+1,-1,p) for a,e in enumerate(pp) for b,f in enumerate((n0,n1,D))),o);z=(-1)**j*m0*(ts[k]-ts[i])*[K8,K9,K10][j]
  if re=='arithmetic':z,rm0=divmod(z,w);assert not rm0
  weights.append(z)
 func=lambda ps:sum((c*P for c,P in zip(weights,ps)),o);P=lambda e,t:func([(i-e)*(i-t) for i in ts]);Q=lambda e,t:func([i*(i-e)*(i-t) for i in ts]);PQ=lambda e,t:(P(e,t),Q(e,t));L0,L1=PQ(ta,tb);ax,bx=U(ta)*pow(ha,-1,p),U(tb)*pow(hb,-1,p)
 def divs(q,g):
  a,b=divmod(q,g);assert not b;return a
 def evrow(j):
  pb,qb=PQ(tb,g*j);pa,qa=PQ(ta,g*j);hs=phi(j);return det([[qb,-pb,ax],[qa,-pa,bx],[hs*L1,-hs*L0,U(g*j)]])*pow((j-a)*(j-b),-1,p)
 grid=[i for i in range(9) if i not in (a,b)][:5];base=L.prod
 q=sum((evrow(i)*base(one,[(s-j)*pow(i-j,-1,p) for j in grid[:3] if j!=i]) for i in grid[:3]),o)
 for j in grid[3:]:assert sum((coeff(q,2,i)*j**i for i in range(3)),o)==evrow(j)
 exp=g*(g*g+2*g*w-w*w)*(w*w*(g-w)**2*(2*g-w)**2 if re=='star' else (2*g**3-g*g*w-4*g*w*w+w**3)*w**4);q=divs(q,exp);Gap=w*(g-w)*(2*g-w) if re=='star' else w*w;pb,qb=PQ(tb,g*s);pa0,qa=PQ(ta,g*s);B0=divs(bx*qb-ax*qa,Gap);B1=divs(g*(ax*pa0-bx*pb),Gap);C0=divs(U(g*s)*qb-ax*phi(s)*L1,(s-a)*Gap);C1=divs(g*(ax*phi(s)*L0-U(g*s)*pb),(s-a)*Gap)
 # Direct coefficients of the true y-ordinate at two interpolation slopes; evaluate/cancel its padded y=A root only in polynomial arithmetic.
 def read(rho):
  h=phi(y)+rho*(y-a)*(y-b)*(y-s);return divs(U(g*y)*(qb-g*y*pb)-ax*h*(L1-g*s*L0),y-a)
 R0=read(0);R1=read(1)-R0;extra=tr(ea)*R0-tr(pa)*R1;return h,q,B0,B1,C0,C1,tr(Q5),extra
def literal(fr,re,p,v,sh=5):
 H,q,B0,B1,C0,C1,Q5,extra=direct_pieces(fr,re,p,v,sh);red=lambda a:mred(a,1,H);M=lambda a,b:red(a*b);q=red(q);a,b,c=[coeff(q,2,j) for j in (2,1,0)];P=[C0,C1];results=[]
 for P0,lo,hi,n in ((Q5,B0,B1,4),(extra,B0,B1,7),(Q5,C0,C1,6)):
  d=P0.degrees()[3];lo,hi=red(lo),red(hi);raw=red(sum(red(coeff(P0,3,j)*red((-lo)**j)*red(hi**(d-j))) for j in range(d+1)));assert raw.degrees()[2]==n;uu=[coeff(raw,2,i) for i in range(n+1)];A=[H.context().constant(1),a];C=[H.context().constant(1),c];T=[H.context().constant(2),-b];ac=M(a,c)
  for j in range(2,n+1):A.append(M(A[-1],a));C.append(M(C[-1],c));T.append(red(-M(b,T[-1])-M(ac,T[-2])))
  out=H.context().constant(0)
  for i in range(n+1):
   out+=M(M(uu[i],uu[i]),M(A[n-i],C[i]))
   for j in range(i+1,n+1):out+=M(M(uu[i],uu[j]),M(M(C[i],A[n-j]),T[j-i]))
  out=red(out);results.append((un4(H.resultant(out,1)),out))
 return payment(fr,re,p,v,sh,H,results)
if __name__=='__main__':
 for p,vs in CPL:
  for v,fr,re in itertools.product(vs,('star','arithmetic'),('star','arithmetic')):literal(fr,re,p,v)
