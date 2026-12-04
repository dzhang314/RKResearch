"""Two genuine terminal alternatives and the fixed finite commutative algebras."""
from spectral import *
from flint import nmod_poly

def honest_fibres(pre,q,g,eq,gb):
 s,xx,a,N,E,gv,bt,m,D,d,cfs=pre
 factors=[P0([-K(1)/m,1]) for m in (5,2)]+[gb];gg=g
 for no,A in enumerate(factors):
  ax=Field(A);tt=ax.poly(D)
  for f in eq:tt=ax.gcd(tt,ax.poly(f))
  assert len(tt)==2;lam=-tt[0]
  if no==2:
   assert all(not ax.ev(uu[0],lam) for uu,vv in cfs)
   assert reduce(P0.gcd,[A]+[ax.ev(u,lam) for uu,vv in cfs for u in uu[1:]]).degree()==0
  else:
   assert not lam
   rows=[[ax.ev(j,lam) for j in uu] for uu,vv in cfs]
   rows=[[i.c[0] for i in row] for row in rows if all(row)];assert rows
   u=rows[0];xi=[r/v for r,v in zip(d,u)]
   vals=[]
   for k in (0,1):
    v=[sum(N[i][j]*s[j]**k*xi[j] for j in range(4))/xi[i] for i in range(4)]
    L=sum((P0(monic(s[j] for j in range(3) if j!=i))*(v[i]/prod((s[i]-s[j] for j in range(3) if i!=j),start=K(1))) for i in range(3)),P0(0))
    assert all(L(z)==v0 for z,v0 in zip(s,v));vals.append(L)
   assert vals[0].gcd(vals[1])==P0([0,1])
  while gg.degree()>0:
   h=gg.gcd(A)
   if h.degree()==0:break
   gg,r=gg.div(h);assert not r
 assert gg.degree()==11
 c,di,GG,red,rd,R,agg=residue(pre,gg)
 assert agg.degrees()==(0,0)
def modular(pre,p=479,w=44):
 assert (131769*w**8-1197900*w**6+3314190*w**4-2689500*w**2+30625)%p==0
 def val(n):return sum(int(t.numer())*pow(int(t.denom()),-1,p)*pow(w,j,p) for j,t in enumerate(n.w))%p
 c=nmod_mpoly_ctx.get(('a','b'),p)
 def red(poly):
  re={}
  for (i,j,k),t in poly.terms():re[i,j]=(re.get((i,j),0)+int(t.numer())*pow(int(t.denom()),-1,p)*pow(w,k,p))%p
  return c.from_dict(re)
 s,xx,a,N,E,gv,bt,m,D,d,cfs=pre;di=red(D);rd=lambda f:f%di
 z=lambda n:c.constant(val(n));mul=lambda f,g:rd(f*g)
 R=[lib.common_result([red(i) for i in uu],N,s,d,lambda f,g:rd(f+g),mul,K(1),z) for uu,v in cfs]
 norms=[di.resultant(v,'a') for v in R]
 g=reduce(lambda a,b:a.gcd(b),norms)
 return c,di,rd,red,z,R,norms,g
def tailgate(pre,q,fn):
 s,xx,a,N,E,gv,bt,m,D,d,cfs=pre
 c,di,rd,red,z=fn
 mu=lambda a,b:rd(a*b)
 def mul(*a):return reduce(mu,a)
 def add(*a):return rd(sum(a,z(K(0))))
 P=[j for j in range(4) if j!=q]
 X,Y,Z=s[3],s[2],s[1];ke=-bt[3]*X**2;L=[g*(xx[j]-a) for j,g in enumerate(gv)]
 ret=[]
 for uu,vv in cfs:
  v=[red(i) for i in vv];u=[add(*[mul(z(N[j][i]),v[j]) for j in range(4)]) for i in range(4)]
  h=[mul(z(d[i]),*[v[j] for j in range(4) if j!=i]) for i in range(4)]
  if q==0:
   V=h
  else:
   lo=add(*[mul(h[j],z(s[j]-s[q]),u[j]) for j in P]);lm=add(*[mul(h[j],z((s[j]-s[q])*L[j])) for j in P])
   uu=[add(mul(v0,lm),-mul(lo,z(l))) for v0,l in zip(u,L)]
   V=[mul(hj,uu[q]) if j!=q else -add(*[mul(h[k],uu[k]) for k in P]) for j,hj in enumerate(h)]
  U,V,W=V[1:]
  TN=mul(z(X/(2*(Y-X)*ke)),add(mul(z(-bt[2]*Y**2),W),-mul(z(ke),V)))
  AA=add(mul(z(bt[1]*Z**2/2),W),mul(z(ke/2),U))
  BB=add(mul(z(bt[1]*Z**3/3),W,V),mul(z(ke),U,add(mul(z(Z/3),V),mul(z((2*Y/(3*X)-1)*(Z-X)),TN))))
  term=add(mul(add(mul(z(ke/(bt[2]*Y)),V),mul(z(X),W)),add(BB,-mul(z(X),AA,V))),-mul(z(X*(Y-X)),AA,W,V),-mul(z(ke*(Y-X)*(Z-X)),U,TN,W))
  ret.append(term)
 return ret
def split(lam,ax,t):
 out=[ax.zero]*(len(t)-1)
 if not out:return [],t[0]
 for i in reversed(range(len(out))):
  out[i]=ax.cut(t[i+1]+(lam*out[i+1] if i+1<len(out) else ax.zero))
 return out,ax.cut(t[0]+lam*out[0])
def raw_fibres(pre):
 s,xx,a,N,E,gv,bt,m,D,d,cfs=pre
 gg=common_anchor(pre)
 gates=[]
 for i in range(4):
  co=[u[i] for u,v in cfs];g=reduce(P0.gcd,[norm(D,f) for f in co]);assert g.degree()==3
  ax=Field(g);tt=ax.poly(D)
  for f in co:tt=ax.gcd(tt,ax.poly(f))
  assert len(tt)==2;lam=-tt[0]
  assert all(not ax.ev(f,lam) for f in co)
  assert reduce(P0.gcd,[g]+[ax.ev(u[j],lam) for u,v in cfs for j in range(4) if j!=i]).degree()==0
  gates.append((g,lam))
 for den in [5,2]:
  g=P0([-K(1)/den,1]);gates.append((g,P0(0)))
 def project(p=479,w=44):
  c,di,rd,red,z,rs,ns,gcommon=modular(pre,p,w)
  def pol(f):
   return sum((z(k)*c.gens()[1]**j for j,k in enumerate(f.c)),c.constant(0))
  def conv(f):
   return sum((pol(k)*c.gens()[0]**i for i,k in enumerate(f)),c.constant(0))
  fa=pol(gg);assert fa.degrees()==(0,gg.degree()) and fa.leading_coefficient()==1
  # ri mod fixed monic slope, new D0 which is monic in intercept
  for G,tt,what in cells:
   gd=pol(G);df=conv(tt);rd=lambda f:(f%df)%gd
   assert gd.degrees()[1]==G.degree() and gd.leading_coefficient()==1 and df.degrees()[0]==len(tt)-1 and df.leading_coefficient()==1
   rs2=[rd(r) for r in rs] # full D remainders remain valid when restricted to the complement factor of D
   inn=[df.resultant(r,'a') for r in rs2]
   first=reduce(lambda a,b:a.gcd(b),[gd,*inn])
   for q in (0,1,2,3):
    # If no slope passes all prefix norms, no additional test required.
    if first.degrees()[1]<=0:continue
    ts=tailgate(pre,q,(c,di,rd,red,z))
    h=reduce(lambda a,b:a.gcd(b),[first,*[df.resultant(r,'a') for r in ts]])
    if h.degrees()[1]>0:
     # Some intercepted norms may come from different intercepts. Gcd all true equations in each residual slope fibre.
     for fac,e in h.factor()[1]:
      def np(l):return nmod_poly(l,p)
      m2=np([sum(int(c0) for (i,j),c0 in fac.terms() if j==k) for k in range(fac.degrees()[1]+1)])
      def cut(a):return a%m2
      def inv(a):u,v,_=a.xgcd(m2);assert u.degree()==0;return v%m2
      def p2(f):
       aa=[np([0]) for _ in range(f.degrees()[0]+1)]
       for (i,j),v in f.terms():aa[i]+=np([0]*j+[int(v)])
       return Field.trim([cut(a) for a in aa])
      def gcd(a,b):
       while b:
        v=inv(b[-1])
        while len(a)>=len(b):
         k=len(a)-len(b);z0=cut(a[-1]*v)
         for j,x in enumerate(b):a[j+k]=cut(a[j+k]-z0*x)
         Field.trim(a)
        a,b=b,a
       return a
      d0=p2(df)
      for r in rs2+ts:d0=gcd(d0,p2(r))
      if len(d0)!=1:
       raise AssertionError((what,q,fac,len(d0)-1))
  return True
 cells=[]
 for i,(g,lam) in enumerate(gates):
  ax=Field(g);tt=ax.poly(D);k=0
  while len(tt)>1:
   tt1,r=split(lam,ax,tt)
   if r:break
   tt=tt1;k+=1
  assert k
  cells.append((g,tt,i))
  while gg.degree()>0:
   gq,r=gg.div(g)
   if r:break
   gg=gq
 cells.append((gg,[tout(y) for y in DT(D)],-1))
 assert gg.degree()==55 and [len(t)-1 for g,t,i in cells[:-1]]==[3,3,3,3,0,3]
 return project()
