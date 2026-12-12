from pathlib import Path
from hashlib import sha256
from contextlib import redirect_stdout
from io import StringIO
from functools import reduce
from itertools import combinations
from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx
import runpy

base=Path(__file__).resolve().parent.parent
source=base/'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-both-pairs-finite-eleventh'
assert sha256((source/'SHA256SUMS').read_bytes()).hexdigest()=='9f2eb3c5375ae84373ba960ecaf269ac2daf9c1d5be55f74b86ffb8d4116dd4a'
assert sha256((source/'replay.py').read_bytes()).hexdigest()=='652b4f1f71ae9cbba0a88462e7f929d751da780681ac76c9654a4e480c4fd591'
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

  E4=fq_default_ctx(p,4,var='w');Z4=fq_default_poly_ctx(E4)
  embed_def=Z4([E4(int(a))for a in F.modulus().coeffs()])
  embedded=[a for a,r in embed_def.roots()if r==1];assert len(embedded)==2
  v=embedded[0]
  emb=lambda a:sum((E4(int(c))*v**i for i,c in enumerate((a if hasattr(a,'polynomial')else F(a)).polynomial().coeffs())),E4(0))
  lift=lambda q:Z4([emb(q[i])for i in range(q.degree()+1)])
  candidates=lift(Hg).roots();assert len(candidates)==2 and all(n==1 for _,n in candidates)
  sp,yp,tp,xp=map(emb,(S,y,t,xx))
  P4,m4,W004,Wv04,R04,R14,Ru4,J4,K4,V11,C0,C1,Ct=map(lift,(PP,m,W00,Wv0,R0,R1,Ru,j,K,*C11))
  vy4,wy4,v104,w104,a0,a1=map(emb,(vy,wy,v10,w10,b0,b1))
  F0=lambda a:a*a*(2-a)
  wh0=lambda a:a*a*(a-1)*(3*a-7)/3
  whbase=lambda a,b:W004(a)+Wv04(a)*b
  mp=lambda a,b:P4(a)-m4(a)*b
  DD=lambda a:-5*a*J4(a)
  sing4=[E4(1),xp];pair4=[E4(2),sp,yp]
  I34=lift(I3);Q4=lift(Q);Qs4=list(map(lift,Qs))
  assert DD(yp)!=0
  records4=[]
  for z,mult in candidates:
   set_globals(F=E4)
   assert z not in sing4+pair4 and Q4(z)!=0
   k,u,l=[P(z)/Q4(z)for P in Qs4]
   R3=R04+k*R14+u*Ru4+l*J4
   qq=-3*k*Z4.gen()/2+u*(Z4.gen()-2)
   v7=R3(sp)-qq(sp)*m4(sp)-F0(sp)
   v9=R3(yp)-qq(yp)*m4(yp)-vy4
   assert k!=-4 and v7!=F0(sp) and v9!=vy4
   w7,w9=mp(sp,v7),mp(yp,v9)
   v11,w11=V11(z),mp(z,V11(z))
   c0,c1,ct=[K4(z)*A(z)for A in (C0,C1,Ct)]
   tau98=(w9-whbase(yp,v9))/DD(yp)
   tau109=(a1-vy4*(a0+a1))/(v9-vy4);tau108=a0+a1-tau109
   tau119=(c1-vy4*(c0+c1))/(v9-vy4);tau118=c0+c1-tau119
   base=[(E4(1),E4(1),E4(0)),(E4(2),E4(-4),E4(0)),(E4(2),k,-(k+4)/3),
         (sp,F0(sp),wh0(sp)),(sp,v7,w7)]
   donors=[(yp,vy4,wy4),(yp,v9,w9),(xp,v104,w104),(z,v11,w11)]
   M=[[b[i]for b in [beta(x,h)for x,h,w0 in base]]for i in range(5)]
   MI=inverse(M);assert MI is not None
   T=lambda x:x**6
   fit=[sum((T(nd[0])*MI[i][j]for i,nd in enumerate(base)),E4(0))for j in range(5)]
   old=[T(a)-dot(fit,beta(a,b))for a,b,c in donors]
   taps=[[],[],[],[],[],[],[tau98],[tau108,tau109],[tau118,tau119,ct]]
   nodes=base+donors
   vals=[dot(fit,gam(x,v))+sum((r*s for r,s in zip(old,tap)),E4(0))-x**7/7
         for (x,v,w0),tap in zip(nodes,taps)]
   slopes=[];intercepts=[]
   for i,j0 in ((1,2),(3,4),(5,6)):
    ai,xj=nodes[i],nodes[j0];assert ai[0]==xj[0]
    aa=(vals[j0]-vals[i])/(xj[1]-ai[1])
    slopes.append(aa)
    intercepts.append((vals[i]-aa*ai[1])/P4(ai[0]))
   p0=interpolation(Z4,pair4,slopes)
   q0=interpolation(Z4,pair4,intercepts)
   L0=interpolation(Z4,sing4,[(vals[i]-v*p0(x)-P4(x)*q0(x))/(v*I34(x))
                                for i in (0,7)for x,v,w0 in (nodes[i],)])
   predicted=lambda x,v:v*(p0(x)+I34(x)*L0(x))+P4(x)*q0(x)
   assert all(predicted(x,v)==r for (x,v,w0),r in zip(nodes[:-1],vals[:-1]))
   residual=vals[-1]-predicted(z,v11)
   assert residual!=0
   records4.append(str(residual))
  set_globals(F=F)
  records.append((str(xx),str(Hg.monic()),len(records4)))
 return records

r=main(29,2,7,17)
assert len(r)==2 and all(v[-1]==2 for v in r)
print('both true square determinants degree 4, common gcd with all three numerators = 1')
for x,h,k in r:print(f'tenth {x}: original grade-seven rank-loss polynomial {h}; all {k} roots fail the true scalar primitive')
print('no free-square or grade-seven rank singularity at actual eleventh in the F138 silent both-pairs chart')
