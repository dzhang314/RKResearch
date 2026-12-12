from pathlib import Path
from hashlib import sha256
from contextlib import redirect_stdout
from io import StringIO
from itertools import combinations
from functools import reduce
from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx
import runpy

base=Path(__file__).resolve().parent.parent
source=base/'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-both-pairs-finite-eleventh'
assert sha256((source/'SHA256SUMS').read_bytes()).hexdigest()=='9f2eb3c5375ae84373ba960ecaf269ac2daf9c1d5be55f74b86ffb8d4116dd4a'
assert sha256((source/'replay.py').read_bytes()).hexdigest()=='652b4f1f71ae9cbba0a88462e7f929d751da780681ac76c9654a4e480c4fd591'
assert sha256((base/'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-both-pairs-eleventh-nonsingular'/'SHA256SUMS').read_bytes()).hexdigest()=='269ecdb44aee1ac9c8ba63dcaa96d15cc03471862829c1dcf48e8e4825836178'
with redirect_stdout(StringIO()):
    old=runpy.run_path(str(source/'replay.py'))
setup,det,solveMat,inverse,D5,dot,f0,whv=[old[n] for n in ('setup','det','solveMat','inverse','D5','dot','f0','whv')]
def set_globals(**d):
    setup.__globals__.update(d)

def interpolation(R,nodes,values):
    X=R.gen()
    whole=R(0)
    for x,v in zip(nodes,values):
        term=R(v)
        for y in nodes:
            if x!=y:term=term*(X-y)/(x-y)
        whole+=term
    return whole
def main(p,tt,S0,y0):
 global P,C,Z,X,zero,F
 P=p;C=fmpz_mod_poly_ctx(p);Z=C;X=C.gen();zero=C(0)
 set_globals(P=P,C=C,Z=Z,X=X,zero=zero)
 Jg,Wg,Lg,PVg,AA0,BB0,R00,R10,Dg,Eg,co0=setup(S0)
 FF=fq_default_ctx(p,2,var='u');R=fq_default_poly_ctx(FF)
 Y=R.gen();nn=lambda P:R([FF(int(P[i]))for i in range(P.degree()+1)])
 W00=nn(Wg(X,0));Wv0=nn(Wg(X,1)-Wg(X,0))
 ellH=[nn(a)for a in Lg];AA=[nn(a)for a in AA0];BB=[nn(a)for a in BB0];R0,R1=nn(R00),nn(R10)
 W=lambda x,v:W00(x)+Wv0(x)*v
 j=nn(Jg)
 co=[[FF(a)for a in row]for row in co0]
 X=Y;Z=R;zero=R(0);F=FF
 set_globals(Z=Z,X=X,zero=zero,F=F)
 t,S,y=map(F,[tt,S0,y0])
 A,B=D5(2*t),D5(t);rho=(16*B-5*A)/(3*A);kap=(S-rho)/(4*(S-1));sigma=1+kap
 PP=-4*D5(t*X)/(3*A)
 m=F(1)/3+(A+4*B)*(X-2)/(3*A)+kap*(X-1)*(X-2)
 K=(X-2)*(X-S)
 N,rm=divmod(PP-W00,K);assert rm==0 and m+Wv0==sigma*K
 vy=N(y)/sigma;wy=W(y,vy)
 ell=[(a(y)+b(y)*vy)/(vy*j(y))for a,b in zip(AA,BB)]
 Delta=lambda x:-5*x*j(x)
 def beta(x,v):return [x,x*x,x**3,v,x**4+(x-1)*v/5]
 def gam(x,v):return [(x*x-v)/2,(x**3-v)/3,(x**4+(x-2)*v)/4,(1-x)*v,(x**5+v*(x*x+x-3))/5]
 def E(i,x,v,w):
  T=(x**5,x*x*v,w)[i]
  return T-sum((a*b for a,b in zip(co[i],beta(x,v))),F(0))-ellH[i]*Delta(x)
 mk=lambda x,v:PP(x)-m(x)*v
 vv=[(y,v,mk(y,v))for v in (F(0),F(1))]
 def rows(vv,scale=False):
  L=[]
  for i in range(3):
   hc,ac=BB[i]-ell[i]*j,AA[i]
   if scale:
    hc,r0=divmod(hc,K);ac,r1=divmod(ac,K);assert r0==0 and r1==0
   L.append([hc,*[E(i,*a)for a in vv],ac])
  L.append([sigma*Z(1) if scale else sigma*K,*[Z(Delta(a[0]))for a in vv],-N if scale else -K*N])
  return L
 A10=rows(vv)
 B10,rm=divmod(det(A10),(X-1)*(X-2)**2*(X-S)**2*(X-y)**2)
 assert rm==0 and B10.degree()==2 and len(B10.roots())==2
 assert all(z.polynomial().degree()<=0 for z in B10.coeffs())
 assert all(x0.polynomial().degree()==1 and mul==1 for x0,mul in B10.roots())
 def rank_at(M0,x,n):
  for rows in combinations(M0,n):
   u=solveMat([[a(x)for a in rr[:n]]for rr in rows],[-rr[n](x)for rr in rows])
   if u is not None:
    assert all(sum((a(x)*c for a,c in zip(rr[:n],u)),rr[n](x))==0 for rr in M0)
    return u
  return None

 def gram(M0,u,k):
  A=[[a(u) for a in row[:k]]for row in M0];b=[-row[k](u)for row in M0]
  G=[[sum((a[i]*a[j]for a in A),F(0))for j in range(k)]for i in range(k)]
  c=[sum((r[i]*z for r,z in zip(A,b)),F(0))for i in range(k)]
  return solveMat(G,c)
 assert gram(A10,F(1),3)==rank_at(A10,F(1),3) and gram(A10,F(1),3) is not None
 Ru=-(S-2)*whv(S)/f0(S)*X*(X-1)*(X-2)/(S*(S-1)*(S-2))
 def eq(x,v,w):
  return [v*R1(x)-3*x*w/2,v*Ru(x)+(x-2)*w,v*j(x)]
 def rhs(x,v,w):return v*v-v*R0(x)
 records=[]
 for xx,mul in B10.roots():
  M0=gram(A10,xx,3);assert M0 is not None and M0==rank_at(A10,xx,3)
  v10,b0,b1=M0;w10=mk(xx,v10)
  assert w10==W(xx,v10)+(b0+b1)*Delta(y)
  assert xx not in (F(0),F(1),F(2),S,y)
  assert v10!=0 and vy!=0
  ww=[*vv,(xx,v10,w10)]
  A11=rows(ww,True)
  den0=det([r[:-1]for r in A11])
  den,rem=divmod(den0,X-y);assert rem==0 and den.degree()==0
  C11=[]
  for i in range(4):
   qi,ri=divmod(det([[(-r[-1]if k==i else r[k])for k in range(4)]for r in A11]),X-y)
   assert ri==0 and qi.degree()<=(3 if i==0 else 4)
   C11.append(qi/den[0])
  Vp=C11[0];Wp=PP-m*Vp
  assert Vp(1)==1 and Wp(1)==0 and Vp(xx)==v10 and Wp(xx)==w10
  SQ=[[Z(a)for a in eq(*v)]for v in [(y,vy,wy),(xx,v10,w10)]]+[eq(X,Vp,Wp)]
  sqb=[Z(rhs(*v))for v in [(y,vy,wy),(xx,v10,w10)]]+[rhs(X,Vp,Wp)]
  pad=(X-1)*(X-xx)
  Q,rem=divmod(det(SQ),pad);assert rem==0 and Q.degree()==4
  Qs=[]
  for i in range(3):
   q,r=divmod(det([[sqb[j]if i==l else a for l,a in enumerate(row)]for j,row in enumerate(SQ)]),pad)
   assert r==0 and q.degree()<=4
   Qs.append(q)
  assert reduce(lambda a,b:a.gcd(b),[Q]+Qs).degree()==0

  pair=[F(2),S,y];sing=[F(1),xx]
  assert all(PP(a)!=0 for a in pair)
  phi=lambda x:sum([132*(t*x)**7/7,-330*(t*x)**6/6,300*(t*x)**5/5,-120*(t*x)**4/4,20*(t*x)**3/3,-(t*x)**2/2])
  I3=(X-2)*(X-S)*(X-y)
  Ha,rem=divmod(phi(X)-PP*interpolation(R,pair,[phi(a)/PP(a)for a in pair]),I3)
  assert rem==0 and Ha.degree()<=4
  La=interpolation(R,sing,[Ha(1),Ha(xx)/v10])
  Hg,rem=divmod(Ha-Vp*La,pad)
  assert rem==0 and Hg.degree()==2 and Q.gcd(Hg).degree()==0
  assert all(Hg(a)!=0 for a in [F(1),F(2),S,y,xx])
  assert [(q.degree(),e0)for q,e0 in Hg.factor()[1]]==[(2,1)]

  lowH=[h-e*j0 for h,e,j0 in zip(BB,ell,[j]*3)]
  lowC=AA[:]
  for i in range(3):
   lowH[i]+=ellH[i]*sigma*K
   lowC[i]-=ellH[i]*K*N
  lowH.append(sigma*K);lowC.append(-K*N)
  def pd(x,v,w):
   return [hf-dot(a,beta(x,v))for hf,a in zip((x**5,x*x*v,w),co)]+[Delta(x)]
  d3=[pd(*a)for a in ww]
  d4=pd(X,Vp,Wp)
  ld=[det(list(map(list,zip(*d3,[Z(h==i)for h in range(4)]))))for i in range(4)]
  Dp=I3*pad
  dj,rem=divmod(dot(ld,d4),Dp);assert rem==0 and dj.degree()==0
  hj,rem=divmod(dot(ld,lowH),I3);assert rem==0 and hj.degree()==0
  assert all(dot(ld,u)==0 for u in d3)
  c3=[K*v for v in C11[1:]]
  assert all(a*Vp+b+sum(x[i]*t for x,t in zip(d3,c3))==0 for i,(a,b)in enumerate(zip(lowH,lowC)))
  vb=[(F(1),F(1),F(0)),(F(2),F(-4),F(0)),(F(2),F(0),mk(F(2),F(0))),
      (S,f0(S),whv(S)),(S,F(0),mk(S,F(0)))]
  bd=[*vb,*ww]
  Bmat=[[col[i]for col in [beta(x,v)for x,v,w in vb]]for i in range(5)]
  assert inverse(Bmat) is not None
  M=lambda A:list(map(list,zip(*A)))
  data=[]
  for ti,T in enumerate((lambda x,v,w:x**6,lambda x,v,w:x**3*v,lambda x,v,w:x*w)):
   ft=solveMat(M(Bmat),[T(*nn)for nn in vb]);assert ft is not None
   It=lambda x,v:dot(ft,gam(x,v))
   dt=lambda x,v,w:T(x,v,w)-dot(ft,beta(x,v))
   sT=lambda x:x**7/7 if ti==0 else 0*x
   yd=dt(y,vy,wy)
   # The two virtual y heads use the extension of the actual 8,9 advance line.
   eqt=[It(x,v)-sT(x)for x,v,w in vb]
   eqt.extend(It(x,v)-sT(x)+(w-W(x,v))*yd/Delta(y)for x,v,w in vv)
   eqt.append(It(xx,v10)-sT(xx)+dot((b0,b1),[dt(*a)for a in vv]))
   p0=[];q0=[]
   for i,k0 in ((1,2),(3,4),(5,6)):
    a,v,w=bd[i];b,u,Wb=bd[k0]
    assert a==b
    sl=(eqt[k0]-eqt[i])/(u-v)
    p0.append(sl);q0.append((eqt[i]-v*sl)/PP(a))
   p0=interpolation(R,pair,p0);q0=interpolation(R,pair,q0)
   LT=interpolation(R,sing,[(eqt[i]-bd[i][1]*p0(bd[i][0])-PP(bd[i][0])*q0(bd[i][0]))/(I3(bd[i][0])*bd[i][1])for i in (0,7)])
   p0+=I3*LT
   assert all(r==v*p0(x)+PP(x)*q0(x)for (x,v,w),r in zip(bd,eqt))
   es=[dt(*a)for a in ww]
   Ft=It(X,Vp)-sT(X)+dot(es,c3)-Vp*p0-PP*q0
   nt,rm=divmod(Ft,Dp);assert rm==0 and nt.degree()<=2
   for sel in combinations(range(4),3):
    sol=solveMat([[a[i]for i in sel]for a in d3],es)
    if sol is not None:
     rl=[F(0)]*4
     for i,u in zip(sel,sol):rl[i]=u
     break
   else:raise AssertionError('low donor rank')
   rt,rr=divmod(dt(X,Vp,Wp)-dot(rl,d4),Dp);assert rr==0 and rt.degree()<=1
   ap,rm=divmod(It(X,F(1))-It(X,F(0))-p0-dot(rl,lowH),I3)
   assert rm==0 and ap.degree()<=1
   data.append((nt,ap,rt*(hj[0]/dj[0])))
  yield dict(locals())
for d in main(29,2,7,17):
 F,R,xx=d['FF'],d['R'],d['xx'];z=R.gen()
 G,P,m,R0,R1,Ru,j,Q,Qs,h,L=(d[k]for k in ('Vp','PP','m','R0','R1','Ru','j','Q','Qs','Hg','La'))
 data=d['data']
 def col(g,i):return g[i]if i<=g.degree()else F(0)
 def conv(a,b):
  r=[R(0)]*(len(a)+len(b)-1)
  for i,x in enumerate(a):
   for j,y in enumerate(b):r[i+j]+=x*y
  return r
 def coef_b(n,h):
  n2,n1,n0=[col(n,i)for i in [2,1,0]]
  h2,h1,h0=[col(h,i)for i in [2,1,0]]
  al,be,ga=n2*h1-n1*h2,n2*h0-n0*h2,n1*h0-n0*h1
  return [be*z+ga,al*z+be]
 n,a,e=data[0];n1,a1,e1=data[1]
 Bs,B1=coef_b(n,h),coef_b(n1,h)
 C=conv([a[0]-e,a[1]],B1);D=conv([a1[0]-e1,a1[1]],Bs);E=conv([col(L,0),col(L,1)],coef_b(n1,n))
 quad=[i-j+k for i,j,k in zip(C,D,E)]
 assert [v.degree()for v in quad]==[2,2,1]
 c0,c1,c2=quad[0][2],quad[1][2],quad[2][1]
 assert c1!=0 and c2!=0 and c1+c2==0
 o=-c0/c1
 assert e[1]!=0 and o not in (F(1),F(2),d['S'],d['y'],xx)
 k,u,l=[P0[4]/Q[4]for P0 in Qs]
 theta=R0+k*R1+u*Ru+l*j;qq=-3*k*z/2+u*(z-2)
 S0=G*G-G*theta-qq*(P-m*G)
 assert S0.degree()==5 and S0(o)!=0
 da=h[2]*(a[1]-e[1])+col(n,2)*col(L,1)
 alpha=Bs[1][1]
 DLD=2*G[3]-theta[3]+qq[1]*m[2]
 sig=-S0[5]-DLD*alpha/da
 assert da!=0 and sig!=0
 print('tenth',xx,'finite residue',o,'square',S0(o),'infinite ratio 1 head pivot',da,'square derivative',sig)
print('the actual eleventh is integral at every extension of the checked F138/tenth place; no finite residue exclusion')
