"""Literal fourth and fifth moment reads, actual cofactor ordinates, and inverse Hilbert matrix on individual clocks."""
from itertools import combinations
from functools import reduce
from flint import fq_default_poly_ctx
def calc(K,G,v,u,ss):
 P=fq_default_poly_ctx(K);z=P.gen();A=K(2+2*v);B=K(3+4*v);m=K(1+6*v)/2;ha=(A-1)/2;hb=(B-1-m)/2;s=K(ss);y=K(6+4*v)-s;ns=(A,B,s,y);H=lambda j:(A*B-(A+B+A*B)*j+(1+(A+B)/2)*j*j-j**3/3)/(-K(4)/3+2*(A+B)-2*A*B);hs=H(s);hh=(ha,hb,hs);assert H(A)==ha and H(B)==hb and all(not x.is_zero() for x in hh)
 L=lambda x:x**4-2*x**3+K(9)/7*x*x-K(2)/7*x+K(1)/70;C=lambda x:x**3-K(3)/2*x*x+K(3)/5*x-K(1)/20;line=lambda a,b,x:((B-x)*a+(x-A)*b)/(B-A)
 la=lambda j:line(L(G*A)/ha,L(G*B)/hb,j);va=lambda j:line(K(1),(hb+m*ha)/hb,j);vt=lambda j:line((A**3+A-1-A**4/4)/ha,(B**3+B-1-m+m*A**3-B**4/4)/hb,j)
 moments=lambda j,h:(j-1-2*h,j*j/2-j-2*h,j**3/3-j*j-4*h/3);M0,M1,M2=moments(s,hs);aa=(B*M0-M1)/(B-A);bb=M0-aa;assert aa*A**2+bb*B**2==M2;E2=(s-A)*(s-B);d=(L(G*s)-la(s)*hs)/E2;ra=(hs+aa*ha+bb*hb-va(s)*hs)/E2;rt=(s**3-s**4/4+2*hs+aa*A**3+bb*B**3-vt(s)*hs)/E2
 def reads(h):
  m0,m1,m2=moments(y,h);ww=[]
  for i in range(3):
   j,k=[x for n,x in enumerate(ns[:3]) if n!=i];a=ns[i];ww.append((m2-(j+k)*m1+j*k*m0)/((a-j)*(a-k)))
  assert all(sum((a*x**j for a,x in zip(ww,ns[:3])),K(0))==v for j,v in enumerate((m0,m1,m2)))
  ab=h+sum((w*x for w,x in zip(ww,hh)),K(0))-va(y)*h;tb=y**3-y**4/4+2*h+sum((w*x**3 for w,x in zip(ww,ns[:3])),K(0))-vt(y)*h;return (d*ab-ra*(L(G*y)-la(y)*h),d*tb-rt*(L(G*y)-la(y)*h))
 a0=reads(K(0));a1=reads(K(1));ax=[(b-a,-a) for a,b in zip(a0,a1)]
 es=[G*i for i in ns];x=1-G;c=x-G*u;k=K(1+2*u-u*u);peaks=[*es[:3],c,x];anchor=[*es[:3],x];D=G**2*(B-A)*(s-A)*(s-B)*hs
 prod=lambda q:reduce(lambda a,b:a*b,q,K(1));delta=lambda v:prod(v[j]-v[i] for i,j in combinations(range(len(v)),2));wgt=lambda ns,i:prod(ns[i]-x for j,x in enumerate(ns) if j!=i)
 def lag(ns,val,t):return sum((a*prod(t-x for j,x in enumerate(ns) if j!=i)/wgt(ns,i) for i,a in enumerate(val)),K(0))
 gram=((16,-120,240,-140),(-120,1200,-2700,1680),(240,-2700,6480,-4200),(-140,1680,-4200,2800))
 assert all((sum((K(gram[i][k])/(k+j+1) for k in range(4)),K(0))-K(int(i==j))).is_zero() for i in range(4) for j in range(4))
 mon=[[],[]];rows=[[] for _ in range(7)]
 for S in (lambda e:e*L(e),lambda e:-L(e),lambda e:C(e)):
  F=lambda j:D*lag(peaks[:3],[S(e)/h for e,h in zip(peaks[:3],hh)],j);Fx=F(x);Fc=F(c);Fy=F(es[3]);W=[delta(peaks)*L(e)/wgt(peaks,j) for j,e in enumerate(peaks)];W0=Fx-z*S(x);W1=k*Fc-2*z*S(c);W2=k**2*sum((W[j]*(D/h)**2*S(e) for j,(e,h) in enumerate(zip(peaks,hh))),K(0))+z*(k**2*W[4]*Fx+2*k*W[3]*Fc)
  for j,v0 in enumerate((W0,W1,W2)):rows[j].append(P(v0))
  yr=[]
  for i,e in enumerate(anchor):
   lam=prod(es[3]-x0 for j,x0 in enumerate(anchor) if j!=i)/wgt(anchor,i);v0=P((D/hh[i])**2*S(e)) if i<3 else z*Fx;yr.append(v0*(L(e)*lam))
  R=-delta(anchor)*sum(yr,P(0))
  for j,(E,M) in enumerate(ax):
   rows[3+j].append(P(E*D*S(es[3])-M*Fy));rows[5+j].append(P(delta(anchor)*D*E*Fy*L(es[3]))+M*R)
   wt=[hs*hs*M*M/ha**2,hs*hs*M*M/hb**2,M*M,hs*hs*E*E];ww=[delta(ns)*a*S(e)/wgt(ns,i) for i,(a,e) in enumerate(zip(wt,es))];rhs=[sum((r*e**j for r,e in zip(ww,es)),K(0)) for j in range(4)];q=[sum((K(t)*a for t,a in zip(row,rhs)),K(0)) for row in gram];val=lambda x:sum((b*x**j for j,b in enumerate(q)),K(0));mon[j].append(L(x)*val(c)-L(c)*val(x))
 return mon,ax,rows
