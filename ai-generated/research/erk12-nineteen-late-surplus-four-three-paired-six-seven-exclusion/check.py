"""Exact characteristic-zero local multiplicities and one projective reduction."""
from flint import fmpq_mpoly_ctx,fmpq_poly,fmpq
from functools import reduce
C=fmpq_mpoly_ctx.get(('u','t','S','y','X'),'lex')
u,t,S,y,X=C.gens();cc=C.constant; Q=fmpq
pU=u*u+t*t-Q(10,11);pT=t**4-Q(10,11)*t*t+Q(5,33)
one=cc(1)
def red(f):return (f%pU)%pT
def mul(*args):return reduce(lambda f,g:red(f*g),args,one)
def ev(f,z):return red(f.compose(u,t,S,y,z))
def at(f,z):
 g=cc(0)
 for c in reversed(split(f,2)):g=red(g*z+c)
 return g
def iny(f,z):return red(f.compose(u,t,S,z,X))
def div(f,g):
 q,r=divmod(f,g)
 assert r.is_zero(),(f.degrees(),g.degrees(),r.degrees())
 return red(q)
def integ(f):return C.from_dict({(i,j,s,y,x+1):v/(x+1) for (i,j,s,y,x),v in f.terms()})
def split(f,j):
 d=f.degrees()[j]
 return [C.from_dict({tuple(0 if k==j else v for k,v in enumerate(es)):c for es,c in f.terms() if es[j]==i}) for i in range(d+1)]
def bezrt(f,g):
 f=split(f,4);g=split(g,4);f += [cc(0)]*(4-len(f));g += [cc(0)]*(4-len(g))
 B=lambda j,i:mul(f[j],g[i])-mul(f[i],g[j])
 a,b,c,d,e,h=B(1,0),B(2,0),B(3,0),B(2,1)+B(3,0),B(3,1),B(3,2)
 return red(mul(a,mul(d,h)-mul(e,e))-mul(b,mul(b,h)-mul(c,e))+mul(c,mul(b,e)-mul(c,d)))
def kinv(v):
 assert not v.is_zero() and all(i<=0 for i in v.degrees()[2:])
 v1=v.compose(-u,t,S,y,X);h=mul(v,v1)
 h1=h.compose(u,-t,S,y,X); k=mul(h,h1)
 k1=k.compose(t,u,S,y,X); det=mul(k,k1)
 assert det.is_constant() and not det.is_zero()
 return red(mul(v1,h1,k1)/det.leading_coefficient())
def divmon(f,g,j):
 # division in K[S] or K[S,y], including polynomial coefficients in other vars
 if g.is_zero():raise ZeroDivisionError()
 if f.is_zero():return f
 cs=split(f,j);ds=split(g,j);m=len(ds)-1;n=len(cs)-1
 assert n>=m,(j,n,m)
 ans=[cc(0)]*(n-m+1)
 ib=None
 if all(d<=0 for d in ds[-1].degrees()[2:]): ib=kinv(ds[-1])
 for k in range(n,m-1,-1):
  val=cs[k]
  if val.is_zero():continue
  c=mul(val,ib) if ib is not None else divmon(val,ds[-1],2)
  ans[k-m]=c
  for i in range(m):cs[k-m+i]-=mul(c,ds[i])
 assert all(v.is_zero() for v in cs[:m]),('bad-div',j,g.degrees(),f.degrees(),next(v.degrees() for v in cs[:m] if not v.is_zero()))
 v=(u,t,S,y,X)[j]
 return sum((p*v**i for i,p in enumerate(ans)),cc(0))
def syldet(f,g,j,n,m):
 ff=split(f,j);gg=split(g,j)
 ff+= [cc(0)]*(n+1-len(ff));gg+= [cc(0)]*(m+1-len(gg))
 # columns increasing unknown y powers; overall sign immaterial
 d=n+m
 rows=[]
 for i in range(m):rows.append([cc(0)]*i+ff+[cc(0)]*(m-1-i))
 for i in range(n):rows.append([cc(0)]*i+gg+[cc(0)]*(n-1-i))
 cache={0:one}
 for i,row in enumerate(rows):
  nxt={}
  for mask,vv in cache.items():
   for k,p in enumerate(row):
    if mask>>k&1 or p.is_zero():continue
    nm=mask|(1<<k)
    val=mul(vv,p); neg=(mask>>(k+1)).bit_count()%2
    nxt[nm]=nxt.get(nm,cc(0))+(-val if neg else val)
  cache=nxt
 return cache[(1<<d)-1]
nodes=[cc(Q(1,2)),(1+t)/2,(1-t)/2,(1+u)/2,(1-u)/2]
def go(idx,mode):
 be,ee=[(0,1),(1,0),(1,2),(1,3)][idx]
 beta,eps=nodes[be],nodes[ee]
 roots=[r for m,r in enumerate(nodes) if m not in [be,ee]]
 if mode==0:
  a,b=cc(2),S;P=-mul(*(beta*X-r*S for r in roots));W=ev(P,cc(1))
 else:
  a,b=S,cc(2);P=-mul(*(beta*X/2-r for r in roots));W=ev(P,cc(1))
 w0=-X**3*(3*X**2-15*X+20)/12;w1=(14-3*X**2-3*X)/12
 J2=(X-1)*(X-a); J=J2*(X-b);G=X*(X-a)*(X-b)
 K0=w0+Q(5,4)*X**2*(X-2)**2*(X-S);K1=w1+Q(5,4)*(X-2)*(X-S)
 pa,pb=ev(P,a),ev(P,b); dl=(a-1)*pa
 ls=(X-1)*(mul(pa,ev(w1,a))+mul(W,ev(w0,a)))
 B=div(mul(dl,W,K0)+mul(dl*K1-ls,P),J2)
 U=mul(dl,ev(w0,b));U0=ev(ls,b)-mul(dl,ev(w1,b));U1=ev(J2,b)
 Delta=(a-1)*(b-1)*(a-b);D0=mul(Delta,pa,U)
 v1=(a-b)*(X-a)*(X-b);va=(b-1)*(X-1)*(X-b);vb=-(a-1)*(X-1)*(X-a)
 ys=[]
 for N in [G,G*X,G*X**2,-K0]:
  I=integ(N)
  c0=-mul(ev(I,cc(1)),v1,pa,U)-mul(W,ev(I,a),va,U)-mul(ev(I,b),U0,vb,pa)
  c1=-mul(ev(I,b),U1,vb,pa)
  D=div(-mul(D0,W,I)-mul(P,c0)-mul(c1,B),J)
  ys.append(div(mul(D0,W,ev(P,y),I)+mul(P,mul(c0,ev(P,y))+mul(c1,ev(B,y))+mul(J,ev(D,y))),J2*(X-y)))
 zs=[div(W*y**(i+1)-ev(P,y),y-1) for i in range(3)]
 T=3*S**2-15*S+20
 if mode==0:
  dY=mul(S**4,S-1,S-2,pa); dQ=S**3;dR=mul(S**6,W,W,pa,pa,T**3); dM=mul(S**12,W,W,W,W,pa,pa,pa,pa)
 else:
  dY=mul((S-1)**2,S-2,pa); dQ=S-1;dR=mul(pa,pa);dM=mul(pa,pa,pa,pa)
 Y=[divmon(f,dY,2) for f in ys]
 Qy=divmon(div(mul(ev(B,y),pb)-mul(ev(P,y),ev(B,b)),y-b),dQ,2);Py=ev(P,y)
 F=Y[3]
 K01=mul(zs[0],Y[1])-mul(zs[1],Y[0]);K02=mul(zs[0],Y[2])-mul(zs[2],Y[0])

 def ordinary(g):
  r=bezrt(F,g);r=divmon(r,dR,2);r=divmon(r,Py,3);r=divmon(r,Py,3);r=divmon(r,Qy,3);return r
 A=ordinary(K01);D=ordinary(K02)
 sden,snum=(S,beta) if mode==0 else (cc(2),beta)
 def h4(r):return mul(sden*r-snum,sden*r-snum*a,sden*r-snum*y,sden*r-snum*X)
 L=[cc(0)]*3
 for r in roots:
  j,k=[w for w in roots if w!=r]
  v=mul(r,r,r-eps,r-eps,h4(j),h4(k))
  for i,z in enumerate([mul(j,k),-j-k,one]):L[i]+=mul(v,z)
 t0=(1-beta)/2
 v2=mul(1-X,kinv(t0))
 pv=-mul(*(1-t0*X-r for r in roots))
 EE=div(4*pv-mul(ev(pv,cc(2)),X*(3*X**2-15*X+20)),X-2)
 E=split(ev(EE,v2),4);E+=[cc(0)]*(3-len(E))
 L0=mul(L[1],E[0])-mul(L[0],E[1]); L1=mul(L[2],E[0])-mul(L[0],E[2]); L2=mul(L[2],E[1])-mul(L[1],E[2])
 CG=mul(L0,L2)-mul(L1,L1)
 M=syldet(F,CG,4,3,4)
 M=divmon(M,dM,2)
 for i in range(4):M=divmon(M,Py,3)
 return A,D,M,roots,beta,eps,pa,W,T
def hor(f,j,x):
 v=cc(0)
 for a in reversed(split(f,j)):v=red(v*x+a)
 return v
def multpoint(f,s0,targets,m):
 h=f
 for a in range(m):
  g=hor(h,2,s0)
  for b in range(m-a):
   assert all(hor(g,3,z).is_zero() for z in targets),('multiplicity failed',a,b)
   g=g.derivative(3)
  h=h.derivative(2)
def revS(f,n):
 return C.from_dict({(i,j,n-k,m,x):v for (i,j,k,m,x),v in f.terms()})
def two_centers(polys,sm):
 # base is K[S]/sm, either sm=S or sm=3S^2-15S+20
 def rr(z):return red(z)%sm
 def p(*args):return reduce(lambda f,g:rr(f*g),args,one)
 def inverse(v):
  if sm==S:return kinv(v)
  bar=v.compose(u,t,5-S,y,X);norm=p(v,bar)
  assert norm.degrees()[2]<=0
  return p(bar,kinv(norm))
 f=rr(polys[-1][0]);c=split(f,3)
 assert len(c)==9
 aa=inverse(c[8]);B=p(c[7],aa)/4;C0=(p(c[6],aa)-6*p(B,B))/4
 q=y*y+B*y+C0
 assert not rr(B*B-4*C0).is_zero()
 for f,m in polys:
  g=f
  for a in range(m):
   # monic q^(m-a) divides the a-th transverse derivative in the residue field
   d=p(*([q]*(m-a))); ds=split(d,3);cs=split(rr(g),3); n=len(ds)-1
   assert ds[-1]==one
   for i in range(len(cs)-1,n-1,-1):
    v=cs[i]
    if v.is_zero():continue
    for j in range(n):cs[i-n+j]-=p(v,ds[j])
   assert all(v.is_zero() for v in cs[:n]),('two centers',m,a)
   g=g.derivative(2)
def certify(idx,mode):
 A,D,M,roots,beta,eps,pa,W,T=go(idx,mode)
 assert [f.degrees()[3] for f in (A,D,M)]==[10,10,8]
 bases=[cc(0)]
 for i,r in enumerate(roots):
  z=mul(2,r,kinv(beta)) if mode else mul(2,beta,kinv(r))
  assert all(z!=v for v in bases);bases.append(z)
  assert hor(A,2,z).degrees()[3]==10
  sc=mul(z,kinv(beta)) if mode==0 else mul(cc(2),kinv(beta))
  ys=[mul(w,sc) for j,w in enumerate(roots) if j!=i]
  for f,n in [(A,2),(D,2),(M,2)]:multpoint(f,z,ys,n)

 if mode==0:
  for i,r in enumerate(roots):
   z=mul(beta,kinv(r));assert all(z!=v for v in bases);bases.append(z)
   assert hor(A,2,z).degrees()[3]==10
   ys=[mul(w,kinv(r)) for j,w in enumerate(roots) if j!=i]
   for f,n in [(A,5),(D,5),(M,4)]:multpoint(f,z,ys,n)
  for f,n in [(A,10),(D,10),(M,8)]:
   assert all(i+j>=n for (u0,t0,i,j,x),v in f.terms())
  assert (A%S).degrees()[3]==10 and (A%T).degrees()[3]==10
  two_centers([(A,2),(D,2),(M,2)],T)
  assert max(s+y for (u,t,s,y,x),v in A.terms())<=37
  assert max(s+y for (u,t,s,y,x),v in M.terms())<=40
  cap=616

 else:
  assert A.degrees()[2]<=12 and M.degrees()[2]<=16
  assert (revS(A,12)%S).degrees()[3]==10
  two_centers([(revS(A,12),2),(revS(M,16),4)],S)
  cap=240

 from flint import nmod_poly,nmod_mpoly_ctx
 pp=653
 K=nmod_mpoly_ctx.get(('S','y'),pp);ss,yy=K.gens()
 ts=[z for z in range(pp) if (33*z**4-30*z*z+5)%pp==0]
 tz=ts[0];uz=next(z for z in ts if (11*(tz**2+z**2)-10)%pp==0)
 def finite(f):
  ans={}
  for (i,j,k,l,m),c in f.terms():
   v=int(c.numerator)*pow(int(c.denominator),-1,pp)%pp
   v=v*pow(uz,i,pp)*pow(tz,j,pp)%pp
   assert m==0
   ans[k,l]=(ans.get((k,l),0)+v)%pp
  return K.from_dict(ans)
 aa,dd,mm=map(finite,[A,D,M])
 sl=aa.resultant(dd,1);ma=aa.resultant(mm,1)
 assert ma.degrees()[0]==cap,(cap,ma.degrees())
 h=sl.gcd(ma)
 lh=finite(pa)**8
 if not mode:lh*=finite(T)**8*finite(W)**40*ss**80
 assert lh.degrees()[0]==(24 if mode else 240)
 assert (h*lh.leading_coefficient()-lh*h.leading_coefficient()).is_zero(),('gcd',idx,mode,h.degrees(),lh.degrees())
 print('orbit',idx,'placement',('double-4/5' if mode else 'double-6/7'),
       '| exact finite/infinity multiplicities verified | modular projection degrees',
       sl.degrees()[0],ma.degrees()[0],'| common degree',h.degrees()[0],flush=True)
if __name__=='__main__':
 for idx in range(4):
  for mode in (0,1):certify(idx,mode)
 print('All 20 ordered failure pairs, both placements: no admissible paired sixth/seventh clock.')
