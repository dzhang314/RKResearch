from pathlib import Path
from hashlib import sha256
from contextlib import redirect_stdout
from io import StringIO
from functools import reduce
from itertools import permutations,combinations
from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
import runpy

base=Path(__file__).resolve().parent.parent
f=base/'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-active-paired-complete'/'replay.py'
assert sha256((f.parent/'SHA256SUMS').read_bytes()).hexdigest()=='4e6dae8150c34f762ef7e674a26a51712757533f7d1b4b3267ba5c23cedaee13'
assert sha256(f.read_bytes()).hexdigest()=='fa40f18c9f9b0d4b2ef7664b74672ec81530e74eb0f877138f8f08e802e2895d'
with redirect_stdout(StringIO()):old=runpy.run_path(str(f))
setup=old['setup']
def det(M):
 return sum((-1)**sum(p[i]>p[j] for i in range(len(p))for j in range(i+1,len(p)))*
            reduce(lambda a,b:a*b,[M[i][p[i]]for i in range(len(p))])for p in permutations(range(len(M))))
def inverse(A,F):
 n=len(A);M=[r[:]+[F(i==j)for j in range(n)]for i,r in enumerate(A)]
 for k in range(n):
  i=next((i for i in range(k,n)if M[i][k]!=0),None)
  if i is None:return None
  M[k],M[i]=M[i],M[k];v=M[k][k];M[k]=[u/v for u in M[k]]
  for i in range(n):
   if i!=k:
    s=M[i][k];M[i]=[u-s*v for u,v in zip(M[i],M[k])]
 return [r[n:]for r in M]
def solve(M,b,F):
 I=inverse(M,F)
 return None if I is None else [dot(r,b)for r in I]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def beta(x,v):return [x,x*x,x**3,v,x**4+(x-1)*v/5]
def gam(x,v):return [(x*x-v)/2,(x**3-v)/3,(x**4+(x-2)*v)/4,(1-x)*v,(x**5+(x*x+x-3)*v)/5]
def f0(x):return x*x*(2-x)
def wh(x):return x*x*(x-1)*(3*x-7)/3

def fixture(p,t,S0):
 C=fmpz_mod_poly_ctx(p);x=C.gen();D5=C([-1,20,-120,300,-330,132])
 av,bv=D5(2*t),D5(t);T2=3*S0*S0-15*S0+20
 assert S0 not in (0,1,2) and T2%p!=0 and av!=0 and t%p!=0
 Lsc,rr=divmod(16*D5.compose(t*x)-av*x**3*(3*x*x-15*x+20),x-2)
 assert rr==0 and Lsc(S0)==0
 inv=lambda v:pow(int(v)%p,-1,p)
 rho=(16*int(bv)-5*int(av))*inv(3*int(av))%p
 kap=(S0-rho)*inv(4*(S0-1))%p
 sig=(1+kap)%p;assert sig!=0
 setup.__globals__.update(P=p,C=C,Z=C,X=x,zero=C(0))
 j,W,LL,PV,AA,BB,R0,R1,Dlt0,EE,co=setup(S0)
 m=inv(3)+(x-2)*(int(av)+4*int(bv))*inv(3*int(av))+kap*(x-1)*(x-2)
 P=-4*D5.compose(t*x)*inv(3*int(av));K=(x-2)*(x-S0)
 N,rm=divmod(P-W(x,0),K);assert rm==0 and m+W(x,1)-W(x,0)==sig*K
 G=N*inv(sig);assert G(1)==1 and G(0)!=0
 F=fq_default_ctx(p,2,var='u');R=fq_default_poly_ctx(F);X=R.gen()
 lift=lambda q:R([F(int(a))for a in q.coeffs()])
 S=F(S0);sigma=F(sig)
 J,P,m,K,N,G,R0,R1,W00,Wv=map(lift,(j,P,m,K,N,G,R0,R1,W(x,0),W(x,1)-W(x,0)))
 Ru=-(S-2)*wh(S)/f0(S)*X*(X-1)*(X-2)/(S*(S-1)*(S-2))
 A,B,L=[list(map(lift,rows))for rows in (AA,BB,LL)]
 Wbase=lambda x,v:W00(x)+Wv(x)*v
 Wmark=lambda x,v:P(x)-m(x)*v
 E=lambda i,x,v,w:(x**5,x*x*v,w)[i]-dot([F(int(a))for a in co[i]],beta(x,v))
 delta=lambda x:-5*x*J(x)
 rfun=S*(-3*S*S+(2*S-5)*X+11*S-10)/(5*F(T2))
 return dict(locals())

def twelfth(D,ell,sqr,sqq,k,don,taus):
 F,R,X,S,t=D['F'],D['R'],D['X'],D['S'],D['t']
 A,B,J,L,K,N,P,m,sigma,E,delta,Wbase=[D[n]for n in ('A','B','J','L','K','N','P','m','sigma','E','delta','Wbase')]
 v7=sqr(S)-sqq(S)*m(S)-f0(S);w7=P(S)-m(S)*v7
 assert v7!=f0(S) and k!=-4
 base=[(F(1),F(1),F(0)),(F(2),F(-4),F(0)),(F(2),k,-(k+4)/3),(S,f0(S),wh(S)),(S,v7,w7)]
 M=list(map(list,zip(*[beta(x,v)for x,v,w in base])))
 MI=inverse(M,F);assert MI is not None
 ns=base+don;tts=[[],[],[],[],[]]+taus
 phi=lambda x:132*(t*x)**7/7-330*(t*x)**6/6+300*(t*x)**5/5-120*(t*x)**4/4+20*(t*x)**3/3-(t*x)**2/2
 M7=[[v*x**j for j in range(5)]+[w*x**j for j in range(3)]+[phi(x)]for x,v,w in ns]
 V7=inverse(M7,F);assert V7 is not None
 rows=[]
 for i in range(3):
  rows.append([B[i]-ell[i]*J+L[i]*sigma*K,*[R(E(i,*a))for a in don],A[i]-L[i]*K*N])
 rows.append([sigma*K,*[R(delta(x))for x,v,w in don],-K*N])
 for i,T in enumerate((lambda x,v,w:x**6,lambda x,v,w:x**3*v,lambda x,v,w:x*w)):
  fit=[dot([T(*a)for a in base],[MI[j][h]for j in range(5)])for h in range(5)]
  I=lambda x,v:dot(fit,gam(x,v))
  st=lambda x:x**7/7 if i==0 else 0*x
  df=[T(x,v,w)-dot(fit,beta(x,v))for x,v,w in don]
  c=[dot(q,[I(x,v)+dot(df,taps)-st(x)for (x,v,w),taps in zip(ns,tts)])for q in V7]
  pc,qc,l=R(c[:5]),R(c[5:8]),c[8]
  rows.append([I(X,F(1))-I(X,F(0))-pc+m*qc,*[R(a)for a in df],I(X,F(0))-st(X)-P*qc-l*phi(X)])
 singles=[F(1)]+[a[0]for a in don]
 cut=(X-2)**2*(X-S)**2
 for x in singles:cut*=X-x
 assert all(inverse([[a(x)for a in row[:-1]]for row in rows[:5]],F) is not None for x in singles)
 pol,rr=divmod(det([row for i,row in enumerate(rows)if i!=4]),cut)
 assert rr==0 and pol.degree()==2
 sq=[]
 for row in rows[4:]:
  M=rows[:4]+[row]
  h=det([[-r[-1],*r[1:-1]]for r in M]);d=det([r[:-1]for r in M])
  a,re=divmod(h*h-h*d*sqr-sqq*d*(P*d-m*h),cut)
  assert re==0 and a.degree()<=5
  sq.append(a)
 assert reduce(lambda a,b:a.gcd(b),[pol]+sq).degree()==0
 return pol.monic()

def pars(D,don):
 X,J,R0,R1,Ru,F=[D[n]for n in ('X','J','R0','R1','Ru','F')]
 mat=[[v*R1(x)-3*x*w/2,v*Ru(x)+(x-2)*w,v*J(x)]for x,v,w in don]
 a=solve(mat,[v*v-v*R0(x)for x,v,w in don],F);assert a is not None
 k,u,l=a
 return R0+k*R1+u*Ru+l*J,-3*k*X/2+u*(X-2),k

def origin(D,swap):
 F,X,J,A,B,L,G,K,N,P,m,sigma,E,delta,Wbase,rfun=[D[n]for n in
  ('F','X','J','A','B','L','G','K','N','P','m','sigma','E','delta','Wbase','rfun')]
 S=D['S'];w0=G(0);o=(F(0),w0,Wbase(F(0),w0))
 ell=[b(0)/J(0)for b in B]
 Qo,rr=divmod(A[0]+G*(B[0]-ell[0]*J),X*J)
 assert rr==0 and Qo.degree()==2 and Qo.gcd(X*J).degree()==0
 rr0=Qo.roots();assert len(rr0)==2 and all(v==1 for _,v in rr0)
 y,z=[u for u,v in rr0][::-1]if swap else [u for u,v in rr0]
 a0,rr=divmod(A[0],X*X*K);assert rr==0
 dn=a0(1)*X+sigma*rfun;up=X*X*a0+rfun*N
 assert dn.degree()==1 and dn.gcd(up).degree()==0 and dn.gcd(X*(X-1)*Qo).degree()==0
 E8=E(1,*o);assert E(0,*o)==0 and E8==2*S*w0 and E8!=0
 don=[o,(y,G(y),Wbase(y,G(y))),(z,G(z),Wbase(z,G(z)))]
 tau=[-(A[1](x)+v*(B[1](x)-ell[1]*J(x)))/E8 for x,v,w in don[1:]]
 assert all(A[i](x)+v*(B[i](x)-ell[i]*J(x))+a*E(i,*o)==0
            for (x,v,w),a in zip(don[1:],tau)for i in range(3))
 sqr,sqq,k=pars(D,don)
 old=X*(X-1)*Qo
 q11,re=divmod(up*up-up*dn*sqr-sqq*dn*(P*dn-m*up),old)
 assert re==0 and q11.degree()==4 and q11.gcd(dn*old*K).degree()==0
 roots=q11.roots();assert len(roots)==4 and all(e==1 for _,e in roots)
 for w,e in roots:
  v=up(w)/dn(w);W=P(w)-m(w)*v
  agg=K(w)*(N(w)-sigma*v)
  t9=agg*(w-z)/((y-z)*delta(y));t10=agg*(w-y)/((z-y)*delta(z))
  t8=-(A[1](w)+v*(B[1](w)-ell[1]*J(w))+
       t9*(E(1,*don[1])-L[1](w)*delta(y))+t10*(E(1,*don[2])-L[1](w)*delta(z)))/E8
  taps=[t8,t9,t10]
  assert all(A[i](w)+v*(B[i](w)-ell[i]*J(w))+
       sum(a*(E(i,*b)-L[i](w)*delta(b[0]))for a,b in zip(taps,don))==0 for i in range(3))
  twelfth(D,ell,sqr,sqq,k,don+[(w,v,W)],[[],[tau[0]],[tau[1],F(0)],taps])
 return len(roots)

def untapped(D,swap):
 F,R,X,J,A,B,L,G,K,N,P,m,sigma,E,delta,Wbase=[D[n]for n in
  ('F','R','X','J','A','B','L','G','K','N','P','m','sigma','E','delta','Wbase')]
 pols=[G]
 for ai,bi in zip(A[:2],B[:2]):
  a,rr=divmod(ai+G*bi,J);assert rr==0 and a.degree()<=3
  pols.append(a)
 M=[[v[i]for i in range(4)]for v in pols]
 r0,r1,r2,r3=[(-1)**i*det([rr[:i]+rr[i+1:]for rr in M])for i in range(4)]
 detc=r1*r1-r0*r2;assert detc!=0
 Q=X*X-(r1*r2-r0*r3)/detc*X+(r2*r2-r1*r3)/detc
 assert Q.gcd(X*J*G).degree()==0
 roots=Q.roots();assert len(roots)==2 and all(m0==1 for _,m0 in roots)
 y,z=[x for x,e in roots][::-1]if swap else [x for x,e in roots]
 vy,vz=G(y),G(z);wy,wz=Wbase(y,vy),Wbase(z,vz)
 ds=[(y,vy,wy),(z,vz,wz)]
 dy,dz=delta(y),delta(z);assert dy!=0 and dz!=0
 LL,HH,ell=[],[],[]
 for i in range(3):
  li=(A[i](y)+vy*B[i](y))/(vy*J(y));ell.append(li)
  assert A[i](z)+vz*B[i](z)==li*vz*J(z)
  bi,rr=divmod(B[i]-li*J,K);ai,rr2=divmod(A[i],K);assert rr==rr2==0
  rt=(X-z)/(y-z)*E(i,*ds[0])/dy+(X-y)/(z-y)*E(i,*ds[1])/dz-L[i]
  LL.append(bi-sigma*rt);HH.append(-ai-rt*N)
 assert all(LL[1](x)!=0 for x in (F(1),y,z))
 q10,re=divmod(LL[0]*HH[1]-LL[1]*HH[0],(X-1)*Q)
 assert re==0 and q10.degree()==2 and q10.gcd(LL[0]*J*Q).degree()==0
 roots=q10.roots();assert len(roots)==2 and all(e==1 for _,e in roots)
 result=0
 for x,e in roots:
  v=HH[0](x)/LL[0](x);W=P(x)-m(x)*v
  assert all(a(x)*v==b(x)for a,b in zip(LL,HH))
  agg=K(x)*(N(x)-sigma*v)
  ty=agg*(x-z)/((y-z)*dy);tz=agg*(x-y)/((z-y)*dz)
  assert W==Wbase(x,v)+ty*dy+tz*dz
  don=ds+[(x,v,W)]
  sqr,sqq,k=pars(D,don)
  M=[]
  for i in range(3):
   bi,rr=divmod(B[i]-ell[i]*J,K);ai,rr2=divmod(A[i],K);assert rr==rr2==0
   M.append([bi+L[i]*sigma,*[R(E(i,*a))for a in don],ai-L[i]*N])
  M.append([R(sigma),*[R(delta(z0))for z0,v0,w0 in don],-N])
  dn=det([r[:-1]for r in M]);up=det([[-r[-1],*r[1:-1]]for r in M])
  assert dn.degree()<=1 and up.degree()<=4 and all(dn(a)!=0 for a in (F(1),y,z,x))
  old=(X-1)*Q*(X-x)
  q11,re=divmod(up*up-up*dn*sqr-sqq*dn*(P*dn-m*up),old)
  assert re==0 and q11.degree()==4 and q11.gcd(dn*old*K).degree()==0
  rr=q11.roots();assert len(rr)==4 and all(e==1 for _,e in rr)
  for w,e in rr:
   a=solve([[v(w)for v in u[:-1]]for u in M],[-u[-1](w)for u in M],F)
   assert a is not None and a[0]==up(w)/dn(w)
   h=a[0];taps=[K(w)*q for q in a[1:]];ww=P(w)-m(w)*h
   assert ww==Wbase(w,h)+dot(taps,[delta(a[0])for a in don])
   twelfth(D,ell,sqr,sqq,k,don+[(w,h,ww)],[[],[],[ty,tz],taps])
   result+=1
 return result

C=fmpz_mod_poly_ctx(11);x=C.gen();D5=C([-1,20,-120,300,-330,132])
ql,r=divmod(16*D5.compose(4*x)-D5(8)*x**3*(3*x*x-15*x+20),x-2)
assert r==0 and ql.degree()==4 and ql.is_irreducible()
print('paired scale curve: full irreducible specialization (11,4)')
q=fixture(19,11,14)
assert [origin(q,v)for v in (False,True)]==[4,4]
print('origin-first witness (19,11,S=14): all 8 prefixes unit-ranked; twelfth quadratic and divided squares coprime')
q=fixture(17,11,16)
assert [untapped(q,v)for v in (False,True)]==[8,8]
print('untapped witness (17,11,S=16): all 16 prefixes unit-ranked; twelfth quadratic and divided squares coprime')
print('both silent nonzero-pivot paired-distinct regimes have finitely many exact scale candidates including exceptions')
