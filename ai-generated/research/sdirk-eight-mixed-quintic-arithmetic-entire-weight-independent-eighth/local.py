"""Actual ordinary-cardinal, undifferentiated cubic-cofactor and fractional sixth tests at fixed clocks."""
from parent import f,p,v,u,physical,lru_cache,reduce,combinations
from field import Field,polynomial_det
def inter(R,xs,ys):
 X=R.gen();a=R([]);b=R([1])
 for x,y in zip(xs,ys):a+=b*((y-a(x))/b(x));b*=X-x
 return a
@lru_cache(None)
def originals():
 rows,geom=f.geometry('arithmetic');ea,et,pa,pt,q,J,rs=rows;return q,J,rs,ea,pa,geom[7],geom[8]
class Graph:
 def __init__(self,F,s,direct):
  self.F=F;self.direct=direct;K,R,U=F.K,F.R,F.U;self.X=X=R.gen();self.s=s;self.A=A=K(2+2*v);self.B=B=K(3+4*v);self.m=m=K(1+6*v)/2;self.ha=ha=(A-1)/2;self.hb=hb=(B-1-m)/2;self.t=U-1;self.c=self.t-u;self.k=K(1+2*u-u*u)
  self.E=(X-A)*(X-B);self.H=R([A*B,-A-B-A*B,1+(A+B)/2,-K(1)/3])/(-K(4)/3+2*(A+B)-2*A*B);self.hs=hs=self.H(s)
  self.L=L=X**4-2*U*X**3+(K(9)/7)*U**2*X**2-(K(2)/7)*U**3*X+U**4/70;self.C=C=X**3-(K(3)/2)*U*X**2+(K(3)/5)*U**2*X-U**3/20;li=lambda z:inter(R,(A,B),(z(A)/ha,z(B)/hb));self.l=l=li(L);self.lc=li(C);self.la=inter(R,(A,B),(K(1),(hb+m*ha)/hb));self.lt=inter(R,(A,B),((A**3+A-1-A**4/4)/ha,(B**3+B-1-m+m*A**3-B**4/4)/hb));self.d=d=(L(s)-l(s)*hs)/self.E(s);F.note(d)
  self.gap=(A,B,s,self.c,self.t)
  for x,z in combinations(self.gap,2):F.note(x-z)
  if direct:
   m0,m1,_=self.ms(s,hs);a=(B*m0-m1)/(B-A);b=m0-a;self.ra=(hs+a*ha+b*hb-self.la(s)*hs)/self.E(s);self.rt=(s**3-s**4/4+2*hs+a*A**3+b*B**3-self.lt(s)*hs)/self.E(s)
  else:self.ra,self.rt=[self.source(z,0)[0] for z in originals()[5:]]
 def source(self,z,pad):
  K,R,U=self.F.K,self.F.R,self.F.U;ds=z.to_dict();N=z.degrees();ans=[K(0) for _ in range((N[5] if len(N)==6 else 0)+1)]
  for ex,a in ds.items():
   i,j,g,r,s=ex[:5];y=ex[5] if len(ex)==6 else 0;assert not(j or r) and g<=pad;ans[y]+=K(int(a.p)*pow(int(a.q),-1,p)%p)*K(pow(v,i,p))*U**(pad-g)*self.s**s
  return R(ans)
 def ms(self,x,h):return (x-1-2*h,x*x/2-x-2*h,x**3/3-x*x-4*h/3)
 def taps(self,y):
  F=self.F;K=F.K;A,B,s=self.A,self.B,self.s;ha,hb,hs=self.ha,self.hb,self.hs;N=self.E(y)*(y-s);d=self.d;ra,rt=self.ra,self.rt;L=self.L;l=self.l
  def rsp(h):
   m0,m1,m2=self.ms(y,h);w=[]
   for a,b,c in ((A,B,s),(B,s,A),(s,A,B)):w.append((m2-(b+c)*m1+b*c*m0)/((a-b)*(a-c)))
   return h+sum((a*b for a,b in zip(w,(ha,hb,hs))),K(0))-self.la(y)*h,y**3-y**4/4+2*h+sum((a*b**3 for a,b in zip(w,(A,B,s))),K(0))-self.lt(y)*h
  a,b=rsp(K(0));c,e=rsp(K(1));aa,tt=c-a,e-b;ea=d*aa+ra*l(y);et=d*tt+rt*l(y);pa=d*a-ra*L(y);pt=d*b-rt*L(y)
  return (pa*et-pt*ea)/(d*N),rt*aa-ra*tt,ra*b-rt*a,ea,-pa
 def quad(self):
  if not self.direct:return self.source(originals()[0],4)
  K,R=self.F.K,self.F.R;xs=[];ys=[]
  for n in range(16):
   x=K(n)
   if any((x-a).is_zero() for a in (self.A,self.B,self.s)):continue
   xs.append(x);ys.append(self.taps(x)[0])
   if len(xs)==5:break
  q=inter(R,xs[:3],ys[:3]);assert all(q(x)==y for x,y in zip(xs,ys));return q
 def reading(self,y):
  if self.direct:
   q,J,h,ea,raw=self.taps(y);assert q.is_zero()
  else:
   _,j,rs,ea0,pa,*_=originals();J=self.source(j,0)(y);off=self.source(rs,0)(y);ea=self.source(ea0,4)(y);h=J*self.H(y)-self.E(y)*(y-self.s)*off;raw=ea*self.H(y)-self.E(y)*(y-self.s)*self.source(pa,4)(y)
  if J.is_zero() and h.is_zero():J,h=ea,raw
  assert not (J.is_zero() and h.is_zero());K=self.F.K
  return (K(1),h/J) if not J.is_zero() else (K(0),K(1))
 def sixth(self,y,hy,S,T):
  # Only called at the 443 regular-algebra fifth readings surviving ordinary cardinality.
  K,R=self.F.K,self.F.R;X=self.X;N4=self.E*(X-self.s)*(X-y);xx=(self.A,self.B,self.s,y);hs=(self.ha,self.hb,self.hs,hy);hs3=inter(R,xx,hs);d,ra,rt=self.d,self.ra,self.rt
  if self.direct:
   xs=[];ys=[];basis=[inter(R,xx,[K(int(i==j)) for j in range(4)]) for i in range(4)]
   for i in range(18):
    x=K(i)
    if any((x-z).is_zero() for z in xx):continue
    def residual(h):
     l4=self.L(x)-self.l(x)*h;tau=self.lt(x)*h+rt/d*l4;A=self.la(x)*h+ra/d*l4;ms=(*self.ms(x,h),x**4/4-x**3+tau-2*h)
     ws=[sum((z[j]*ms[j] for j in range(4)),K(0)) for z in basis]
     assert all((sum((q*zi**j for q,zi in zip(ws,xx)),K(0))-ms[j]).is_zero() for j in range(4))
     return h+sum((q*hi for q,hi in zip(ws,hs)),K(0))-A
    a=residual(K(0));b=residual(K(1))-a;xs.append(x);ys.append((a*T(x)+b*S(x))/N4(x))
    if len(xs)==5:break
   P=inter(R,xs[:3],ys[:3]);assert all(P(x)==w for x,w in zip(xs,ys));return P
  a0,a1,a2,a3=[hs3[i] for i in range(4)];M=ra-a3*rt;B0=a0*(X-1)+a1*(X**2/2-X)+a2*(X**3/3-X**2)+a3*(X**4/4-X**3);B1=1-self.la-2*a0-2*a1-4*a2/3+a3*(self.lt-2);a=M*self.L-d*B0;b=-M*self.l-d*B1;q,r=divmod(a*T+b*S,N4);assert r.is_zero();return q
def audit(G,y):
 F=G.F;K,R=F.K,F.R;U=F.U;X=G.X;A,B,s,c,t=G.gap;E=G.E;k=G.k;hs=G.hs;hden,hnum=G.reading(y);L=G.L;zero=R([]);six=(A,B,s,y,c,t);four=(A,B,c,t);N6=reduce(lambda a,b:a*b,(X-e for e in six),R([1]))
 for x in (A,B,s):F.note(y-x)
 sc=(L,X*L,G.C,zero);tc=(G.l,X*G.l,G.lc,E);N0=[];N1=[];rows=[[] for i in range(6)]
 for S,T in zip(sc,tc):
  b0=inter(R,four,(-T(A)*L(A)/G.ha,-T(B)*L(B)/G.hb,K(0),K(0)));b1=inter(R,four,(K(0),K(0),-2*T(c)*L(c)/k,-T(t)*L(t)));N0.append(b0);N1.append(b1)
  for row,val in zip(rows,([S(s)-hs*T(s)],[hden*S(y)-hnum*T(y)],[T(t),-S(t)],[k*T(c),-2*S(c)],[T(s)*L(s)+hs*b0(s),hs*b1(s)],[hden*T(y)*L(y)+hnum*b0(y),hnum*b1(y)])):row.append(R(val))
 def mass(D,e):
  if G.direct:
   q,rr=divmod(D,X-e);assert rr.is_zero();return sum((q[j]*U**j/(j+1) for j in range(q.degree()+1)),K(0))
  return sum((D[j]*e**(j-1-i)*U**i/(i+1) for j in range(1,D.degree()+1) for i in range(j)),K(0))
 weights=[[mass(N6*X**j,e) for j in range(3)] for e in six]
 def cardinal(S,T):
  vals=[T(e) for e in six];hx=(G.ha,G.hb,hs,hnum);jx=(K(1),K(1),K(1),hden);rows=[]
  for i,j in combinations(range(4),2):rows.append([jx[j]*hx[i]*weights[i][l]*vals[j]-jx[i]*hx[j]*weights[j][l]*vals[i] for l in range(3)])
  for i in range(4):
   for j in (4,5):rows.append([hx[i]*weights[i][l]*vals[j]**2-jx[i]*vals[i]*weights[j][l]*S(six[j]) for l in range(3)])
  rows.append([k*weights[4][l]*vals[5]-2*weights[5][l]*vals[4] for l in range(3)]);return rows
 shape=lambda a,cs:sum((q*w for q,w in zip(cs,a)),zero)
 I=F.kernel([[a[0 if i<2 else 1] for a in row] for i,row in enumerate(rows)])
 if I:
  assert len(I)==1
  S,T=shape(I[0],sc),shape(I[0],tc);assert not F.kernel(cardinal(S,T));F.count('infinite shape eliminated by cardinal rank')
 else:F.count('infinite shape eliminated by row rank')
 mins=[polynomial_det([rows[i] for i in ids],R) for ids in combinations(range(6),4)];g=F.allgcd(mins)
 if not g.degree():F.count('no finite ratio');return
 roots=[(-q[0]/q[1],m) for q,m in g.factor()[1] if q.degree()==1];assert sum(m for z,m in roots)==g.degree()
 for z,m in roots:
  nn=F.kernel([[a(z) for a in row] for row in rows]);assert len(nn)==1;a=nn[0];S,T=shape(a,sc),shape(a,tc);C=cardinal(S,T);sol=F.kernel(C)
  if not sol:F.count('finite cardinal rank');continue
  F.count('cardinal survives');N=T*T*L+S*(shape(a,N0)+z*shape(a,N1));N2,e=divmod(N,N6);assert e.is_zero() and N2.degree()==2
  assert all(sum((q*b for q,b in zip(row,[N2[i] for i in range(3)])),K(0)).is_zero() for row in C)
  F.note(hden);P=G.sixth(y,hnum/hden,S,T);assert P.degree()==2
  # Monic normalization makes the direct four-predecessor tap residual identical up to an allowed scale.
  F.note(F.res(N2.monic(),P.monic()));F.count('full degree-sixth rejection')
