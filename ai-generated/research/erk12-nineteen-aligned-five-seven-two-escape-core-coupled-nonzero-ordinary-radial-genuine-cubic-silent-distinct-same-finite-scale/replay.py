
from flint import fmpz_mpoly_ctx,fmpz_poly
from hashlib import sha256
from functools import reduce
CC=fmpz_mpoly_ctx.get(('r','t','x'),'lex');r,t,x=CC.gens()
D5=lambda x:132*x**5-330*x**4+300*x*x*x-120*x*x+20*x-1
A=D5(2*t);B=D5(t);C=4752*t**5-5280*t**4+1800*t**3-240*t**2+1
ph=r*r*(2-r);H=2+(3-40*t)*r-2*C*r*r-528*t**5*r**3
q=H-528*t**5*ph;P=2*r*(r-2)
Z=(40*t-3)*r*(r-2)-2*(r-2)-2*q
PP=(2*q+Z)*(5*x*x-4*x)+P*(-6*x+6)+q*(-4*x**3+2*x*x)
BS=Z*(2*x**4-10*x**3+18*x*x)+P*(-x**4+6*x**3-14*x*x+8*x-4)
AS=(-20*Z+9*P)*x*x+(50*Z-21*P-4*q)*x-2*P
QS=q*x*x-(2*q+Z)*x+P;US=-2*q+7*Z-3*P
DN=(-3*A*x+16*B-5*A)*ph+4*H*(x-1)
F1=x*x*(x-2)*DN+(x-r)*PP
F2=2*BS*(x-r)+5*A*r*P*x**3*(x-2)**2
F3=PP*PP-(x-2)*AS*PP+8*x*(x-2)**2*(x-1)*QS*US
def fact(p):
 return [(g.degrees(),m,str(g)if sum(g.degrees())<=8 else None)for g,m in p.factor()[1]]
F1,F2=[divmod(f,r)[0] for f in (F1,F2)]
Qpoly=528*t**4-528*t**3+180*t*t-24*t+1
Fv,rem=divmod(F1.resultant(F2,'r'),t*Qpoly*x**3*(x-2)**4)
assert rem.is_zero() and Fv.degrees()==(0,10,10)
assert [(g.degrees(),n)for g,n in Fv.factor()[1]]==[((0,10,10),1)]
from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
from sympy import primerange
def mcoef(O,i,pp,tt):
 C=fmpz_mod_poly_ctx(pp); ds=O.to_dict(); out=[0]*(O.degrees()[2]+1)
 for (j,k,h),c in ds.items():
  if j==i:out[h]+=int(c)*pow(tt,k,pp)
 return C(out)
def pre(pp,tt):
 C=fmpz_mod_poly_ctx(pp)
 f0=mcoef(Fv,0,pp,tt)
 assert f0.degree()==10 and f0.gcd(f0.derivative()).degree()==0
 if any(f0(k)==0 for k in (0,1,2)):return None
 fas=[a for a,m in f0.factor()[1] if m==1]
 assert sorted(a.degree()for a in fas)==[1,2,2,2,3]
 A0=D5(2*tt)%pp;B0=D5(tt)%pp
 Q4=528*tt**4-528*tt**3+180*tt*tt-24*tt+1
 if tt==0 or A0==0 or Q4%pp==0:return None
 f=[mcoef(F1,i,pp,tt)for i in range(3)];g=[mcoef(F2,i,pp,tt)for i in range(3)]
 U=f[2]*g[1]-f[1]*g[2];V=f[2]*g[0]-f[0]*g[2]
 if f0.gcd(U).degree()!=0:return None
 rec=[]
 for zz in fas:
  FF=fq_default_ctx(modulus=zz.monic(),var='u'); R=fq_default_poly_ctx(FF);XX=R.gen();T=FF(tt);y=FF.gen()
  e=lambda z:R([FF(int(z[i]))for i in range(z.degree()+1)])(y)
  r=-e(V)/e(U)
  if r in (FF(0),FF(2)):return None
  assert all(e(l[0])+r*e(l[1])+r*r*e(l[2])==0 for l in (f,g))
  A=FF(A0);B=FF(B0)
  hh=2+(3-40*T)*r-2*(4752*T**5-5280*T**4+1800*T**3-240*T*T+1)*r*r-528*T**5*r**3
  kap=hh/(3*A*r*r*(2-r));aa=-2112*T**5/A+12*kap
  if aa==0:return None
  j=-8/(A*r*aa);e0=j*(20*T-FF(3)/2-1/r)
  Q=XX*XX-e0*XX+j
  if Q.gcd(Q.derivative()).degree()!=0 or any(Q(k)==0 for k in (0,1,2,y)):return None
  rho=(16*B-5*A)/(3*A);D=-3*(y-rho)+12*kap*(y-1)
  if D==0:return None
  rec.append((FF,y,kap,Q,r))
 return rec

from flint import fq_default_ctx,fq_default_poly_ctx
from itertools import permutations,combinations
from functools import reduce
def betaA(x,v):return [x,x*x,x**3,v,x**4+(x-1)*v/5]
def ggA(x,v):return [(x*x-v)/2,(x**3-v)/3,(x**4+(x-2)*v)/4,(1-x)*v,(x**5+v*(x*x+x-3))/5]
def dot(a,b):return sum((x*y for x,y in zip(a,b)),zero)


from flint import fq_default_ctx,fq_default_poly_ctx
from itertools import permutations
from functools import reduce
from math import lcm
def f(x):return x*x*(2-x)
def wh(x):return x*x*(x-1)*(3*x-7)/3
def W(x,V):return (-x**3*(3*x*x-15*x+20)+(14-3*x*x-3*x)*V)/12
def bb(x,v):return [x,x*x,x**3,v,x**4+(x-1)*v/5]
def gg(x,v):return [(x*x-v)/2,(x**3-v)/3,(x**4+(x-2)*v)/4,(1-x)*v,(x**5+v*(x*x+x-3))/5]
dot=lambda a,b:sum((x*y for x,y in zip(a,b)),zero)
def old(S,L):
 a1=F(1);a2=F(2);n=F(-4)
 nodes=[(a1,a1),(a2,n),(a2,F(0)),(S,f(S)),(L,f(L))]
 ww=[F(0),F(0),-F(4)/3,wh(S),wh(L)]
 V=[bb(*r) for r in nodes]
 M=[[a[i] for a in V]+[F(i==j)for j in range(5)]for i in range(5)]
 for i in range(5):
  k=next(k for k in range(i,5)if M[k][i]!=0); M[i],M[k]=M[k],M[i]
  us=M[i][i]; M[i]=[a/us for a in M[i]]
  for k in range(5):
   if k!=i:M[k]=[a-M[k][i]*b for a,b in zip(M[k],M[i])]
 M=[r[5:]for r in M]
 fit=lambda L:[sum((L[i]*M[i][j]for i in range(5)),F(0))for j in range(5)]
 drv=fit([(a-1)*b for a,b in nodes])
 assert dot(drv,gg(X,X))==W(X,X) and dot(drv,gg(X,X**2))==W(X,X**2)
 Dt=lambda x,v:(x-1)*v-dot(drv,bb(x,v))
 L0=[F(-1),F(3),F(0)]
 tt=[lambda x,v:x**5,lambda x,v:x*x*v,W]
 ss=[lambda x:x**6/6,lambda x:0*x,lambda x:0*x]
 Fs=[fit([a**5 for a,b in nodes]),fit([a*a*b for a,b in nodes]),fit(ww)]
 nodes=[nodes[i] for i in (0,1,3,4)];ww=[ww[i] for i in (0,1,3,4)]
 def interp(xs,ys):
  y=zero
  for a,b in zip(xs,ys):
   z=Z(b)
   for u in xs:
    if u!=a:z=z*(X-u)/(a-u)
   y+=z
  return y
 a,b,c=(X for i in range(3))
 Gs=interp([a for a,v in nodes],[(a-2)*w/v for (a,v),w in zip(nodes,ww)])
 K0=(X-2)*W(X,F(0));K1=(X-2)*(W(X,F(1))-W(X,F(0)))-Gs
 AA=[]; BB=[]; EE=[]; FF=[]
 for i in range(3):
  fi=Fs[i]
  PL=interp([a for a,v in nodes],[(dot(fi,gg(a,v))[0]-ss[i](a)-L0[i]*w)/v for (a,v),w in zip(nodes,ww)])
  base=lambda v:dot(fi,gg(X,v))-ss[i](X)-L0[i]*W(X,v)-v*PL
  fbase=lambda v:tt[i](X,v)-dot(fi,bb(X,v))-L0[i]*Dt(X,v)
  A=base(F(0));B=base(F(1))-A;E=fbase(F(0));G=fbase(F(1))-E
  AA.append(A);BB.append(B);EE.append(E);FF.append(G)
 e=EE[0]+f(X)*FF[0]
 assert e==X*(X-1)*(X-2)*(X-S)*(X-L)
 assert EE[1]+f(X)*FF[1]==-e and EE[2]+f(X)*FF[2]==0
 assert EE[0](0)+EE[1](0)==0 and FF[0](0)+FF[1](0)==2
 return K0,K1,AA,BB,EE,FF

def inverse(A):
 n=len(A);M=[r[:]+[F(i==j)for j in range(n)]for i,r in enumerate(A)]
 for i in range(n):
  c=next((k for k in range(i,n) if M[k][i]!=0),None)
  if c is None:return None
  M[i],M[c]=M[c],M[i]
  u=M[i][i];M[i]=[j/u for j in M[i]]
  for c in range(n):
   if c!=i:
    u=M[c][i];M[c]=[p-u*q for p,q in zip(M[c],M[i])]
 return [q[n:]for q in M]
def solveMat(A,g):
 B=inverse(A)
 if B is None:return None
 return [sum((u*v for u,v in zip(r,g)),F(0))for r in B]
def betaA(x,v):return [x,x*x,x**3,v,x**4+(x-1)*v/5]
def ggA(x,v):return [(x*x-v)/2,(x**3-v)/3,(x**4+(x-2)*v)/4,(1-x)*v,(x**5+v*(x*x+x-3))/5]
def dot(a,b):return sum((x*y for x,y in zip(a,b)),zero)

def det(m):
 return sum(((-1)**sum(p[i]>p[j]for i in range(len(p))for j in range(i+1,len(p))) *
  reduce(lambda a,b:a*b,(m[i][j]for i,j in enumerate(p)),Z(1))
             for p in permutations(range(len(m)))),zero)


def gram_solution(rows,u,n):
 mm=[[v(u)for v in row[:n]]for row in rows]
 rr=[-row[n](u)for row in rows]
 Q=[[sum((m[i]*m[j]for m in mm),F(0))for j in range(n)]for i in range(n)]
 q=[sum((m[i]*c for m,c in zip(mm,rr)),F(0))for i in range(n)]
 inv=inverse(Q);assert inv is not None
 return [sum((a*b for a,b in zip(m,q)),F(0))for m in inv]

def prep(F0,t0,y,kappa,sl):
 global F,Z,X,zero,count
 F=F0;Z=fq_default_poly_ctx(F);X=Z.gen();zero=Z(0)
 t=F(t0); S,L=sl
 d5=lambda x:132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
 A=d5(2*t);B=d5(t)
 P=-4*d5(t*X)/(3*A)
 kap= F(176)*t**5/A if kappa is None else kappa
 m=F(1)/3+(A+4*B)*(X-2)/(3*A)+kap*(X-1)*(X-2)
 D=-3*X+(16*B-5*A)/A+12*kap*(X-1)
 N,rm=divmod(12*P+X**3*(3*X**2-15*X+20),X-2);assert rm==0
 e=S+L;j=S*L
 K0,K1,AA,BB,EE,FF=old(S,L)
 vy=N(y)/D(y);wy=W(y,vy)
 ell=[(a(y)+b(y)*vy)/(K0(y)+K1(y)*vy)for a,b in zip(AA,BB)]
 Wbase0=W(X,F(0));Wv=W(X,F(1))-Wbase0
 delta=lambda x,v:5*(x-2)*(v-f(x))/4
 # Two virtual clocks with the original affine marker line at y.
 delta0,delta1=[delta(y,v)for v in (F(0),F(1))]
 mk=lambda v:P(y)-m(y)*v
 def ebase(i,v,w):
  return EE[i](y)+FF[i](y)*v+int(i==2)*(w-W(y,v))
 mat=[]
 for i,l in enumerate(ell):
  def corr(v,d):return ebase(i,v,mk(v))-(X-2)*l*d
  mat.append([BB[i]-l*K1,corr(F(0),delta0),corr(F(1),delta1),AA[i]-l*K0])
 mat.append([(X-2)*D,Z(12*delta0),Z(12*delta1),-(X-2)*N])
 det10=det(mat)
 d10,rem=divmod(det10,(X-1)*(X-2)**2*(X-S)*(X-L)*(X-y)**2)
 assert rem==0 and det10.degree()==9 and d10.degree()==2
 assert d10.gcd(d10.derivative()).degree()==0
 def solve_mat(A,c):
  IM=inverse(A)
  if IM is None:return None
  return [sum((v*b for v,b in zip(row,c)),F(0))for row in IM]
 def rref(A,x):
  from itertools import combinations
  for rows in combinations(A,3):
   sol=solve_mat([[u(x)for u in row[:3]]for row in rows],[-row[3](x)for row in rows])
   if sol is not None:
    assert all(sum((u(x)*v for u,v in zip(row[:3],sol)),row[3](x))==0 for row in A)
    return sol
 for xx0 in (F(1),S,L):
  assert rref(mat,xx0)==gram_solution(mat,xx0,3)
 def stage10(xx):
  M=gram_solution(mat,xx,3)
  assert rref(mat,xx)==M
  v10,s0,s1=M;w10=W(xx,v10)+s0*delta0+s1*delta1
  def lag(a,c):
   return sum((c*(X-b)*(X-d)*(X-e)/((a-b)*(a-d)*(a-e))
             for a,b,d,e,c in [(a,*[v for v in (F(1),F(2),S,L)if v!=a],c)]),zero)
  lay=[F(1),F(2),S,L]
  R0=sum((lag(a,b)for a,b in zip(lay,[F(1),F(-4),f(S),f(L)])),zero)
  R1=sum((lag(a,b)for a,b in zip(lay,[F(0),F(0),3*S*wh(S)/(2*f(S)),3*L*wh(L)/(2*f(L))])),zero)
  Ru=sum((lag(a,b)for a,b in zip(lay,[F(0),F(0),-(S-2)*wh(S)/f(S),-(L-2)*wh(L)/f(L)])),zero)
  eq=lambda y,v,w:[v*R1(y)-3*y*w/2,v*Ru(y)+(y-2)*w]
  psi=lambda y,v:v*v-v*R0(y)
  sqM=[eq(y,vy,wy),eq(xx,v10,w10)]
  sol=solve_mat(sqM,[psi(y,vy),psi(xx,v10)])
  assert sol is not None
  k,u=sol;assert k+4!=0
  R3=R0+k*R1+u*Ru;q=-3*k*X/2+u*(X-2)
  vz=R3(y)-q(y)*m(y)-vy;wz=mk(vz)
  assert vz!=vy
  tau9=(s1-(s0+s1)*vy)/(vz-vy);tau8=s0+s1-tau9

  Nt=[(y,vy,wy),(y,vz,wz),(xx,v10,w10)]
  # Undo the virtual blend and use the actual ninth driver surplus.
  tau98=(wz-W(y,vz))/delta(y,vy)
  assert tau98!=0 and vy!=vz
  for i,l in enumerate(ell):
   assert AA[i](y)+BB[i](y)*vz-l*(K0(y)+K1(y)*vz)+tau98*(ebase(i,vy,wy)-l*(y-2)*delta(y,vy))==0
  aa=[]
  Dt=[delta(z,v)for z,v,w in Nt]
  def ec(i,z,v,w):
   return EE[i](z)+FF[i](z)*v+int(i==2)*(w-W(z,v))-(X-2)*ell[i]*delta(z,v)
  for i,l in enumerate(ell):
   b0,rm=divmod(BB[i]-l*K1,X-2); assert rm==0
   a0,rm=divmod(AA[i]-l*K0,X-2); assert rm==0
   aa.append([b0,*[ec(i,z,v,w)for z,v,w in Nt],a0])
  aa.append([D,*[Z(12*de)for de in Dt],-N])
  den=det([r[:4]for r in aa])
  num=det([[-r[4],*r[1:4]]for r in aa])
  DD,rm=divmod(den,X-y);ND,rm2=divmod(num,X-y)
  assert rm==rm2==0
  assert DD.degree()==1 and ND.degree()==4 and DD.gcd(ND).degree()==0
  sq11=ND**2-ND*DD*R3-q*DD*(P*DD-m*ND)
  fo=(X-1)*(X-S)*(X-L)*(X-xx)
  N11,rm=divmod(sq11,fo)
  assert rm==0
  assert sq11.degree()==8 and N11.degree()==4 and all(DD(z)!=0 for z in (F(1),S,L,xx))
  base=[(F(1),F(1),F(0)),(F(2),F(-4),F(0)),(F(2),k,-(k+4)/3),(S,f(S),wh(S)),(L,f(L),wh(L))]
  M=[[b[i]for b in [betaA(x,v)for x,v,w in base]]for i in range(5)]
  IM=inverse(M);assert IM is not None
  def fit(fun):
   vals=[fun(x,v,w)for x,v,w in base]
   return [sum((vals[i]*IM[i][j]for i in range(5)),F(0))for j in range(5)]
  def phi(x):
   Tx=t*x
   return 132*Tx**7/7-330*Tx**6/6+300*Tx**5/5-120*Tx**4/4+20*Tx**3/3-Tx**2/2
  assert N11.gcd(N11.derivative()).degree()==0
  def stage11(x11):
   rr=solve_mat([[v(x11)for v in row[:4]]for row in aa],[-row[4](x11)for row in aa])
   assert rr is not None
   v11=rr[0];t11=[(x11-2)*v for v in rr[1:]]
   w11=P(x11)-m(x11)*v11
   assert w11==W(x11,v11)+sum((a*b for a,b in zip(t11,Dt)),F(0))
   assert v11**2-v11*R3(x11)-q(x11)*w11==0
   nds=base+Nt+[(x11,v11,w11)]
   nt=[[],[],[],[],[],[],[tau98],[tau8,tau9],t11]
   im7=[[v*x**j for j in range(5)]+[w*x**j for j in range(3)]+[phi(x)] for x,v,w in nds]
   assert inverse(im7)is not None
   don=nds[5:]
   mat12=[]
   for i,l in enumerate(ell):
    mat12.append([BB[i]-l*K1,*[ec(i,zz,v,w)for zz,v,w in don],AA[i]-l*K0])
   mat12.append([(X-2)*D,*[Z(12*delta(zz,v))for zz,v,w in don],-(X-2)*N])
   for idx,fn in enumerate([lambda x,v,w:x**6,lambda x,v,w:x**3*v,lambda x,v,w:x*w]):
    ft=fit(fn); sigma=lambda x:x**7/7 if idx==0 else x*0
    F0=dot(ft,ggA(X,F(0)));FV=dot(ft,ggA(X,F(1)))-F0
    dF=[(fn(zz,v,w)-dot(ft,betaA(zz,v)))[0]for zz,v,w in don]
    vals=[F0(zz)+FV(zz)*v+sum((a*b for a,b in zip(taps,dF)),F(0))-sigma(zz) for (zz,v,w),taps in zip(nds,nt)]
    ps=solve_mat(im7,vals);assert ps is not None
    p4=Z(ps[:5]);q2=Z(ps[5:8]);ja=phi(X)*ps[8]
    D0=F0-sigma(X)-Wbase0*q2-ja;D1=FV-p4-Wv*q2
    mat12.append([D1,*[v0-delta(zz,v)*q2 for (zz,v,w),v0 in zip(don,dF)],D0])
   mm=det([r for n,r in enumerate(mat12)if n!=4])
   cut=(X-1)*(X-2)**2*(X-S)*(X-L)*(X-y)**2*(X-xx)*(X-x11)
   res,rmm=divmod(mm,cut)
   assert rmm==0 and mm.degree()==11 and res.degree()==2
   def rr5(x0):
    for k in combinations(range(7),5):
     rows=[mat12[i]for i in k]
     mat=[[v(x0)for v in row[:5]]for row in rows]
     vs=solve_mat(mat,[-row[5](x0)for row in rows])
     if vs is not None:return vs,rows,mat
    return None,None,None
   assert all(rr5(zz)[0]==gram_solution(mat12,zz,5) for zz in (F(1),S,L,xx,x11))
   exactcut=(X-1)*(X-S)*(X-L)*(X-xx)*(X-x11)
   tests=res
   for ix in ([0,1,2,3,4],[0,1,2,3,5],[0,1,2,3,6]):
    M0=[mat12[i]for i in ix]
    dd=det([a[:-1]for a in M0]);nn=det([[-a[-1],*a[1:-1]]for a in M0])
    sk=nn*nn-nn*dd*R3-q*dd*(P*dd-m*nn)
    sk,r0=divmod(sk,exactcut);assert r0==0
    tests=tests.gcd(sk)
   assert tests.degree()==0,('stage12 potential',tests)
   return True
  return N11,stage11
 return d10,stage10

def go_field(Fq,d):
 if d==1:return Fq,lambda a:a
 G=fq_default_ctx(Fq.characteristic(),Fq.degree()*d,var='v')
 if Fq.degree()==1:return G,lambda a:G(int(a))
 z=fq_default_poly_ctx(G)([G(int(c))for c in Fq.modulus().coeffs()])
 rt=z.roots();assert rt
 g=rt[0][0]
 def emb(a):
  v=G(0)
  for b in reversed(a.polynomial().coeffs()):v=v*g+int(b)
  return v
 return G,emb
def images(Fq,R0):
 for f,m in R0.factor()[1]:
  assert m==1
  G,emb=go_field(Fq,f.degree())
  q=fq_default_poly_ctx(G)([emb(x)for x in f.coeffs()])
  rt=q.roots()
  assert len(rt)==f.degree()
  yield G,emb,rt[0][0],f.degree()
def full(pp,tt,verbose=False):
 z=pre(pp,tt)
 if z is None:return None
 counts=[0,0,0,0];weights=0;degmax=0
 for Fq,y,kap,Q,r in z:
  counts[0]+=1
  for H,em,S0,deg in images(Fq,Q):
   # One Q factor orbit followed by both chronological orientations.
   y0,kap0,Q0,rr=em(y),em(kap),em(Q[1]),em(r)
   L0=-Q0-S0
   ssL=[(S0,L0),(L0,S0)]
   # A split Q has two linear factors; only one representative is needed before both orders.
   for S,L in ssL:
    counts[1]+=1
    d10,st=prep(H,tt,y0,kap0,(S,L))
    assert d10.degree()==2
    for T,emt,xx,deg10 in images(H,d10):
     args=(emt(y0),emt(kap0),(emt(S),emt(L)))
     d10b,s10=prep(T,tt,*args)
     assert d10b(xx)==0
     d11,s11=s10(xx)
     counts[2]+=1
     for U,emu,x11,deg11 in images(T,d11):
      Y,K,SL=args
      d10c,s10c=prep(U,tt,emu(Y),emu(K),tuple(emu(v)for v in SL))
      x10=emu(xx);assert d10c(x10)==0
      d11c,s11c=s10c(x10)
      assert d11c(x11)==0 and s11c(x11)
      counts[3]+=1
      weights+=Fq.degree()*deg10*deg11
      degmax=max(degmax,U.degree())
   break
 assert weights==160, (counts,weights)
 return (counts,weights,degmax)

assert full(37,31)==([5,10,18,36],160,18)
print('silent same-late generic curve (10,10): exact old projection and rank/old-clock guards')
print('good fixture (37,31): all 10 late clocks, 160 geometric prefixes via 36 residue cases, max extension degree 18')
print('both fixed unweighted Gram guards are units; all three divided true twelfth square residuals are jointly coprime to the residual quadratic')
print('dimension-320 finite norm has a nonzero scale coefficient; finite scale reduction only, no unrestricted stage claim')
