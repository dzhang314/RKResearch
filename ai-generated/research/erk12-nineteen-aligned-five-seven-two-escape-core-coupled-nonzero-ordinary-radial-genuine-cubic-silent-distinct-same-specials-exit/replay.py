from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
from hashlib import sha256
import runpy
from flint import fmpz_mod_poly_ctx, fmpz_mpoly_ctx, fmpz_poly
base=Path(__file__).resolve().parent.parent
anchor=base/'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-active-complete'
assert sha256((anchor/'SHA256SUMS').read_bytes()).hexdigest()=='54405c4aa2821c0d244aafc620f71c476688bd162f36285d4b68dd46a9b60685'
assert sha256((anchor/'replay.py').read_bytes()).hexdigest()=='f2daa14b4d7c3989c42e56df33083a6b12790b1f25ede171882a843aeb16d6ef'
with redirect_stdout(StringIO()):active=runpy.run_path(str(anchor/'replay.py'))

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

def main(F0,t0,y,kappa,sl):
 global F,Z,X,zero,count,simple_collisions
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
 Q=(X-S)*(X-L)
 HH=2+(3-40*t)*X-2*(4752*t**5-5280*t**4+1800*t*t*t-240*t*t+1)*X**2-528*t**5*X**3-3*A*kap*f(X)
 mon,rem=divmod(HH,Q)
 assert rem==0 and (mon.degree()==0 or (mon.degree()==1 and mon(2)==0))
 assert N-f(X)*D==4*(X-1)*HH/A
 assert all(v!=0 for v in (t,A,S,L,S-L,S-1,L-1,S-2,L-2,y,y-1,y-2,y-S,y-L,D(y)))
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
 assert len(d10.roots())==2 and all(mul==1 for x,mul in d10.roots()),('tenth split',d10.factor()[1])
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
  assert rref(mat,xx0)is not None
 for xx,n in d10.roots():
  M=rref(mat,xx)
  assert M is not None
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
  assert len(N11.roots())==4 and all(mul==1 for x11,mul in N11.roots()),('eleventh split',N11.factor()[1])
  for x11,mul in N11.roots():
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
   assert all(rr5(zz)[0]is not None for zz in (F(1),S,L,xx,x11))
   tests=res
   audits=[]
   for ix in ([0,1,2,3,4],[0,1,2,3,5],[0,1,2,3,6]):
    M0=[mat12[i]for i in ix]
    dd=det([a[:-1]for a in M0]);nn=det([[-a[-1],*a[1:-1]]for a in M0])
    sk=nn*nn-nn*dd*R3-q*dd*(P*dd-m*nn)
    tests=tests.gcd(sk)
    audits.append((dd,sk))
   for old0 in (F(1),S,L,xx,x11):
    if tests(old0)==0 and any(d(old0)!=0 and sk.derivative()(old0)!=0 for d,sk in audits):
     simple_collisions+=1
     tests,rem=divmod(tests,X-old0);assert rem==0 and tests(old0)!=0
   assert tests.degree()==0,('residue rerun',tests)
   count+=1



def run(p,tt,d):
 global count,simple_collisions
 count=0;simple_collisions=0
 Fq=fq_default_ctx(p,d,var='u')
 R=fq_default_poly_ctx(Fq)
 X0=R.gen(); t=Fq(tt)
 D5=lambda s:132*s**5-330*s**4+300*s**3-120*s*s+20*s-1
 A=D5(2*t);B=D5(t);E=20*t-2
 b=2*X0**4-10*X0**3+18*X0**2;c=-X0**4+6*X0**3-14*X0**2+8*X0-4
 j1=X0**2*(-3*A*X0+16*B-5*A+2112*t**5*(X0-1))-(E*(5*X0**2-4*X0)-6*X0+6)
 c1=-4*X0**2*(X0-1)+4*X0**3-2*X0**2
 j2=E*b+c+5*A*X0**3*(X0-2)
 c2=-2*b
 RR,rem=divmod(j1*c2-j2*c1,X0**2)
 assert rem==0 and RR.degree()==5
 z0=active['fs'][0]
 assert R([Fq(int(a(tt)))for a in z0]).monic()==RR.monic()
 roots=[x for x,n in RR.roots()if n==1]
 assert len(roots)==5,('late split',p,tt,d)
 for x0 in roots:
  j=-c1(x0)/j1(x0) if j1(x0)!=0 else -c2(x0)/j2(x0)
  assert j!=0 and j*j1(x0)+c1(x0)==0 and j*j2(x0)+c2(x0)==0
  Q=X0**2-E*j*X0+j
  rr=[s for s,n in Q.roots()if n==1];assert len(rr)==2,('harmonic split',p,tt,d)
  kap=(-4/(A*j)+2112*t**5/A)/12
  for pair in (rr,rr[::-1]):
   main(Fq,tt,x0,kap,pair)
 return count,simple_collisions


# Recover the full original characteristic-zero degree-two harmonic projection.
D5=lambda x:132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
q4=fmpz_poly([1,-24,180,-528,528]);CC=fmpz_mpoly_ctx.get(('t','x'),'lex');t,x=CC.gens()
A=D5(2*t);B=D5(t);b0=-2*(4752*t**5-5280*t**4+1800*t**3-240*t*t+1)-1056*t**5
E=40*t-3
PP=E*(5*x*x-4*x)+2*(-6*x+6)+b0*(-4*x**3+2*x*x)
DN=-3*A*x+16*B-5*A+2112*t**5*(x-1)
b=2*x**4-10*x**3+18*x*x;c=-x**4+6*x**3-14*x*x+8*x-4
p1=x*x*(x-2)*DN+PP
p2=(40*t-3-2*b0)*b+2*c-5*A*x**3*(x-2)**2
r=p1.resultant(p2,'x');ss=r.to_dict()
assert all(j==0 for i,j in ss)
poly=fmpz_poly([ss.get((i,0),0)for i in range(36)])
assert poly==active['qt'][0]
F28=[h for h,n in poly.factor()[1]if h.degree()==28][0]
goal=fmpz_poly([0,0,0,1])*q4*F28
assert poly/poly.content() in (goal,-goal)
def good(f,p,tt):
 C=fmpz_mod_poly_ctx(p);g=C(f.coeffs())
 assert g.degree()==f.degree() and g(tt)==0 and g.derivative()(tt)!=0
 assert tt!=0 and D5(2*tt)%p!=0
 return C
def ev(v,p,tt):
 a=[0]*(v.degrees()[1]+1)
 for (i,j),s in v.to_dict().items():a[j]+=int(s)*pow(tt,i,p)
 return fmpz_mod_poly_ctx(p)(a)
C=good(F28,31,27)
r1,r2=ev(p1,31,27),ev(p2,31,27)
assert (r1.degree(),r2.degree())==(4,5) and r1.gcd(r2)==C.gen()-6
Fq=fq_default_ctx(31,6,var='u');T=Fq(27)
h2=(-2*(4752*T**5-5280*T**4+1800*T**3-240*T*T+1)-1056*T**5)
u=fq_default_poly_ctx(Fq).gen()
Q=u*u-(40*T-3)/h2*u+2/h2
assert Q==(u-12)*(u-20)
count=0;simple_collisions=0
for pair in ((12,20),(20,12)):main(Fq,27,Fq(6),None,tuple(Fq(s)for s in pair))
assert count==16
print('true harmonic quadratic: degree 28 at (31,27), common x=6 and old pair {12,20}; 16 twelfth cases, simple old-root exclusions',simple_collisions)

C=good(q4,157,138)
r0=active['fs'][0]
assert len(r0)==6 and C([int(a(138))for a in r0]).degree()==5
n,h=run(157,138,24)
assert n==80
print('true harmonic cubic r=2: quartic at (157,138), 5 late clocks and 80 twelfth cases, simple old-root exclusions',h)
print('silent distinct sixth/seventh and same eighth/ninth: degree-two harmonic and r=2 leaves excluded; cubic r!=2 remains')
