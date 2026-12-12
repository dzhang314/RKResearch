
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
assert all(divmod(f,r)[1].is_zero()for f in (F1,F2,F3))
F1,F2,F3=[divmod(f,r)[0] for f in (F1,F2,F3)]
Qpoly=528*t**4-528*t**3+180*t*t-24*t+1
elim=[]
for num,(i,j) in enumerate(((0,1),(0,2),(1,2))):
 F=[F1,F2,F3]
 V=F[i].resultant(F[j],'r')
 ex=[(1,3),(2,4),(2,4)][num]
 qv,rm=divmod(V,(t*Qpoly)**ex[0]*x**ex[1]*(x-2)**4)
 assert rm.is_zero()
 assert qv.degrees()==[(0,10,10),(0,15,15),(0,15,18)][num]
 elim.append([qv])
def tf(poly):
 d=poly.to_dict(); assert all(i==k==0 for i,j,k in d)
 dg=max((j for i,j,k in d),default=-1)
 return fmpz_poly([d.get((0,j,0),0)for j in range(dg+1)])

from flint import fmpz_mod_poly_ctx
assert all(len(q)==1 for q in elim)
ps=[q[0]for q in elim]
pr=[tf(ps[i].resultant(ps[j],'x'))for i,j in ((0,1),(0,2),(1,2))]
gg=reduce(lambda a,b:a.gcd(b),pr)
FF=[f for f,m in gg.factor()[1]if f.degree()==89][0]
assert [g.degree() for g in pr]==[216,246,369]
assert sorted((f.degree(),m)for f,m in gg.factor()[1])==[(1,10),(4,2),(89,1)]
goal=fmpz_poly([1,-24,180,-528,528])**2*fmpz_poly([0,1])**10*FF
assert gg/gg.content() in (goal,-goal)
print('generic harmonic cubic: exact scale degrees 216, 246, 369; only degree 89 remains off t=0 and the filled-root quartic')
def ev(p,tt,q0,X0=None):
 c=fmpz_mod_poly_ctx(p); ds=q0.to_dict(); ix=2 if X0 is None else 0
 v=[0]*(q0.degrees()[ix]+1)
 for mon,q in ds.items():
  if X0 is None:assert mon[0]==0
  v[mon[ix]]+=int(q)*pow(tt,mon[1],p)*(1 if X0 is None else pow(X0,mon[2],p))
 return c(v)


from flint import fq_default_ctx,fq_default_poly_ctx
from itertools import permutations,combinations
from functools import reduce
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

def solrows(A,x,idx):
 rows=[A[i]for i in idx]; n=len(rows)
 return solveMat([[u(x)for u in row[:n]]for row in rows],[-row[n](x)for row in rows])


def check_tenth(p,t0,r0,y0,S0,L0,ex=1):
 global F,Z,X,zero
 F=fq_default_ctx(p,ex,var='u');Z=fq_default_poly_ctx(F);X=Z.gen();zero=Z(0)
 t,r,y,S,L=map(F,[t0,r0,y0,S0,L0])
 A,B=D5(2*t),D5(t);rho=(16*B-5*A)/(3*A)
 HR=2+(3-40*t)*r-2*(4752*t**5-5280*t**4+1800*t*t*t-240*t*t+1)*r*r-528*t**5*r**3
 kap=HR/(3*A*r*r*(2-r));aa=-2112*t**5/A+12*kap
 Q=(X-S)*(X-L);e=S+L;j=S*L;U=7*e-3*j-16;Q2=Q(2)
 assert j==-8/(A*aa*r) and e/j==20*t-F(3)/2-1/r and U!=0 and Q2!=0
 PP=-4*D5(t*X)/(3*A);m=F(1)/3+(A+4*B)*(X-2)/(3*A)+kap*(X-1)*(X-2)
 D=-3*(X-rho)+12*kap*(X-1)
 N,rm=divmod(12*PP+X**3*(3*X**2-15*X+20),X-2);assert rm==0
 assert N-f(X)*D==(X-1)*Q*aa*(X-r)
 va=N(y)/D(y);wa=W(y,va)
 R0=f(X)+2*X*(X-1)*(X-2-U)/U;q=6*Q2*X/U
 vb=R0(y)-q(y)*m(y)-va;wb=PP(y)-m(y)*vb
 assert va!=0 and vb!=0 and va!=vb and 4*Q2/U!=4
 delta=lambda x,v:5*(x-2)*(v-f(x))/4
 assert wa==PP(y)-m(y)*va and delta(y,va)!=0
 I=wb-W(y,vb);tau=I/delta(y,va)
 assert tau!=0
 assert all(v*v-v*R0(y)-q(y)*w==0 for v,w in ((va,wa),(vb,wb)))
 K0,K1,AA,BB,EE,FF=old(S,L)
 ell=[(a(y)+b(y)*va)/(K0(y)+K1(y)*va)for a,b in zip(AA,BB)]
 mat=[]
 def ec(i,l,v,w):
  return EE[i](y)+FF[i](y)*v+int(i==2)*(w-W(y,v))-(X-2)*l*delta(y,v)
 for i,l in enumerate(ell):
  ea,eb=ec(i,l,va,wa),ec(i,l,vb,wb)
  assert AA[i](y)+BB[i](y)*vb-l*(K0(y)+K1(y)*vb)+tau*ea(y)==0
  mat.append([BB[i]-l*K1,ea,eb,AA[i]-l*K0])
 mat.append([(X-2)*D,Z(12*delta(y,va)),Z(12*delta(y,vb)),-(X-2)*N])
 E0=[(row[1](0),row[2](0)) for row in mat[:3]]
 assert all(row[-1](0)==0 for row in mat[:3])
 if not any(a*d-b*c!=0 for (a,b),(c,d) in combinations(E0,2)):return 'origin rank'
 base=det(mat);cut=(X-1)*(X-2)**2*(X-S)*(X-L)*(X-y)**2
 R,rm=divmod(base,cut); assert rm==0
 if base.degree()!=9 or R.degree()!=2:return 'tenth drop'
 coeffs=[]
 for rows in combinations(mat,3):
  den=det([r[:3]for r in rows]);num=det([[-r[3],*r[1:3]]for r in rows])
  coeffs.append((den,num))
 if not all(any(d(a)!=0 for d,h in coeffs) for a in (F(1),S,L)):return 'old rank'
 QF=R
 for de,nu in coeffs:
  QF=QF.gcd(nu*nu-nu*de*R0-q*de*(PP*de-m*nu))
 return int(va),int(vb),str(R.monic()),str(QF)

p,tt,r0,x0=43,20,25,8
c=fmpz_mod_poly_ctx(p)
res=c(FF.coeffs())
assert res.degree()==89 and res(tt)==0 and res.derivative()(tt)!=0
late=[ev(p,tt,f)for f in ps]
assert [v.degree()for v in late]==[10,15,18] and reduce(lambda a,b:a.gcd(b),late)==c.gen()-x0
hm=[ev(p,tt,f,x0)for f in (F1,F2,F3)]
assert [v.degree()for v in hm]==[2,2,3] and reduce(lambda a,b:a.gcd(b),hm)==c.gen()-r0
for s0,l0 in ((4,19),(19,4)):
 assert check_tenth(p,tt,r0,x0,s0,l0)==(34,20,'x^2 + 8*x + 36','1')
print('degree 89 at (43,20): r=25, common late clock x=8, heads 34 and 20; original tenth quadratic contradicted in both harmonic orders')


from flint import fmpz_mpoly_ctx,fmpz_poly,fmpz_mod_poly_ctx
from functools import reduce
D5=lambda x:132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
def fx(x):return 2*x**4-10*x**3+18*x*x,-x**4+6*x**3-14*x*x+8*x-4
def square(x,e,j,k):
 PP=e*(5*x*x-4*x)+j*(-6*x+6)+k*(-4*x**3+2*x*x)
 AS=(-20*e+9*j+40*k)*x*x+(50*e-21*j-104*k)*x-2*j
 QS=k*x*x-e*x+j; US=7*e-3*j-16*k
 return PP,PP*PP-(x-2)*AS*PP+8*x*(x-2)**2*(x-1)*QS*US
# True harmonic quadratic.
CC=fmpz_mpoly_ctx.get(('t','x'),'lex');t,x=CC.gens()
A=D5(2*t);B=D5(t)
C0=4752*t**5-5280*t**4+1800*t**3-240*t*t+1
b0=-2*C0-1056*t**5
E=40*t-3
U0,V0=fx(x);PP,F3=square(x,E,2,b0)
DN=-3*A*x+16*B-5*A+2112*t**5*(x-1)
F1=x*x*(x-2)*DN+PP
F2=(40*t-3-2*b0)*U0+2*V0-5*A*x**3*(x-2)**2
def tf(f):
 d=f.to_dict();assert all(j==0 for i,j in d)
 return fmpz_poly([d.get((i,0),0)for i in range(f.degrees()[0]+1)])
qt=[]
for f,g in ((F1,F2),(F1,F3),(F2,F3)):
 r=tf(f.resultant(g,'x'));qt.append(r)
gg=reduce(lambda x,y:x.gcd(y),qt)
assert [z.degree() for z in qt]==[35,55,65]
q4=fmpz_poly([1,-24,180,-528,528]);t3=fmpz_poly([0,0,0,1])
assert gg/gg.content() in (t3*q4,-t3*q4)
print('true harmonic quadratic: degree 35/55/65 exact scale gcd only t³ and the quartic that fills label 2')
# True harmonic cubic with leftover 2.
CC=fmpz_mpoly_ctx.get(('j','t','x'),'lex');j,t,x=CC.gens()
A=D5(2*t);B=D5(t);U0,V0=fx(x)
P,F3=square(x,j*(20*t-2),j,1)
D0=j*(-3*A*x+16*B-5*A+2112*t**5*(x-1))-4*(x-1)
F1=x*x*D0-P
F2=j*((20*t-2)*U0+V0+5*A*x**3*(x-2))-2*U0
F=[F1,F2,F3]
raw=[F[i].resultant(F[j],'j') for i,j in ((0,1),(0,2),(1,2))]
Q4=fmpz_poly([1,-24,180,-528,528])
def spec(v):
 assert v.degrees()[0]==0
 dh=v.to_dict(); ds=[]
 for k in range(v.degrees()[2]+1):
  ds.append(fmpz_poly([dh.get((0,j,k),0) for j in range(v.degrees()[1]+1)])%Q4)
 cc=[]
 # exact divisors x, x-1, x-2: remove only physical exclusions
 for root in (0,1,2):
  val=lambda:sum((a*root**i for i,a in enumerate(ds)),fmpz_poly())%Q4
  cnt=0
  while len(ds)>1 and val()==0:
   zz=[fmpz_poly()]*(len(ds)-1)
   zz[-1]=ds[-1]
   for k in reversed(range(1,len(ds)-1)):zz[k-1]=(ds[k]+root*zz[k])%Q4
   ds=zz;cnt+=1
  cc.append(cnt)
 while len(ds)>1 and ds[-1]==0:ds.pop()
 return ds,tuple(cc)
fx0=list(map(spec,raw));fs=[a for a,b in fx0]
assert [b for a,b in fx0]==[(2,0,0),(3,0,0),(3,0,2)]

assert [len(v)-1 for v in fs]==[5,9,9]
c=fmpz_mod_poly_ctx(13); rp=c(Q4.coeffs())
assert rp.degree()==4 and rp(12)==0 and rp.derivative()(12)!=0
fv=[c([int(a(12))for a in f])for f in fs]
assert [v.degree()for v in fv]==[5,9,9] and reduce(lambda a,b:a.gcd(b),fv).degree()==0
print('true r=2: exact deflations leave degrees 5/9/9, with constant gcd at (13,12)')
print('active genuine cubic X-divisible marker fully excluded in the scoped core')
