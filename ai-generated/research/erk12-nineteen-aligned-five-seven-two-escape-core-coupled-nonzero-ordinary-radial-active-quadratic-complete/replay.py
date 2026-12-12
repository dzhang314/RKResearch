#!/usr/bin/env python3
# Real active quadratic paired/distinct obstruction, fully guarded exact elimination.

import sympy as s
from sympy import Rational as R
from itertools import permutations
x,v,S,z=s.symbols('x v S z')
f=lambda q:q*q*(2-q)
w=lambda q:q*q*(q-1)*(3*q-7)/3
bb=lambda q,u:[q,q*q,q**3,u,q**4+(q-1)*u/5]
gg=lambda q,u:[(q*q-u)/2,(q**3-u)/3,(q**4+(q-2)*u)/4,(1-q)*u,(q**5+u*(q*q+q-3))/5]
pts=[(1,1),(2,-4),(2,0),(S,f(S)),(S,0)]
W0=s.cancel(5*(gg(x,v)[-1]-((S+3)*gg(x,v)[2]-(2+3*S)*gg(x,v)[1]+2*S*gg(x,v)[0])))

H=[0,0,-R(4,3),w(S),-S**3*(3*S*S-15*S+20)/12]
for (xi,vi),hi in zip(pts,H):assert s.cancel(W0.subs({x:xi,v:vi})-hi)==0
cs=[]
for slope2,slopeD,payD,p2,pS in [(0,0,1,32,S**5),(4,S+2,1,0,0),(-R(1,3),-(S+3)/4,0,-R(4,3),H[-1])]:
 zer=slope2-slopeD
 pf=s.Poly(s.cancel(s.interpolate([(0,0),(1,payD-zer-5*slopeD),(2,p2-80*slopeD),(S,pS-5*slopeD*S**4)],x)),x)
 cs.append([pf.nth(1),pf.nth(2),pf.nth(3),zer,5*slopeD])
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
I=[s.cancel(dot(row,gg(x,v)))for row in cs]
sf=[x**6/6,0,0]
Lv=[];Pv=[];AA=[];BB=[]
for i in range(3):
 l0=[-1,3,0][i]
 ls=s.cancel((I[i].subs({x:S,v:0})-s.sympify(sf[i]).subs(x,S))/H[-1])
 L=s.cancel(l0+(ls-l0)*(x-2)/(S-2));Lv.append(L)
 vals=[s.cancel((I[i].subs({x:a,v:b})-s.sympify(sf[i]).subs(x,a)-w0*L.subs(x,a))/b)
       for a,b,w0 in ((s.Integer(1),1,0),(s.Integer(2),-4,0),(S,f(S),w(S)))]
 Pd=s.cancel(s.interpolate(list(zip([1,2,S],vals)),x));Pv.append(Pd)
 C=s.cancel(I[i]-sf[i]-W0*L-v*Pd)
 AA.append(s.cancel(C.subs(v,0)));BB.append(s.cancel(C.diff(v)))


from sympy import factor,cancel,Poly,resultant,QQ,div
from flint import fmpz_mpoly_ctx, fmpz_poly
t=s.symbols('t')
d5=lambda q:132*q**5-330*q**4+300*q**3-120*q*q+20*q-1
A=d5(2*t); B=d5(t); T2=3*S*S-15*S+20
F=16*d5(t*S)-A*S**3*T2
L=Poly(F,S,t,domain=QQ).exquo(Poly(S-2,S,t,domain=QQ)).as_expr()
P0,rem=div(-16*d5(t*x)-12*A*W0.subs(v,0),(x-2)*(x-S),x)
rhoN=12*A*(S-1)*x+(3*S+5)*A-16*B
T=(x-2)*(x-S)
ra0=cancel(12*T2*AA[0]/(x*x*T))
ra1=cancel(4*T2*AA[1]/(x*x*T))
drv=[-10*S,5*(2+3*S),-5*(S+3),0,5]
Delta=cancel((x-1)*v-dot(drv,bb(x,v)))
E1=cancel((x*x*v-dot(cs[1],bb(x,v))-Lv[1]*Delta)/T)
re1=cancel(T2*E1.subs(v,0)/x)
Rd=-3*S*S+2*S*x+11*S-5*x-10
f0=-(S*Rd*P0+5*A*x*x*ra0)
f1=P0*rhoN*re1+(S-1)*T2*P0**2-15*A*x*x*(x-1)*rhoN*ra1
h1,r1=div(f1,x-1,x)
assert Poly(r1,S,t,domain=QQ).rem(Poly(L,S,t,domain=QQ)).is_zero

bhat=S-1
pays=[]
for ra in (ra0,ra1):
 p,pr=div(x*rhoN*ra-bhat*P0*ra.subs(x,1),x-1,x)
 assert Poly(pr,S,t,domain=QQ).rem(Poly(L,S,t,domain=QQ)).is_zero
 pays.append(p)
ctx=fmpz_mpoly_ctx.get(('S','t'),'lex')
def m2(p):return ctx.from_dict({m:int(c)for m,c in Poly(p,S,t,domain=QQ).terms()})
M=[[m2(Poly(p,x).nth(i))for i in range(4)] for p in (P0,*pays)]
def det3(A):
 return sum(A[0][i]*(A[1][(i+1)%3]*A[2][(i+2)%3]-A[1][(i+2)%3]*A[2][(i+1)%3])for i in range(3))
r=[(-1)**i*det3([a[:i]+a[i+1:]for a in M])for i in range(4)]
g=r[0].gcd(r[1]).gcd(r[2]).gcd(r[3])
assert g==m2(8*T2)
r=[divmod(ri,g)[0]for ri in r]
assert [tuple(ri.degrees())for ri in r]==[(7,15),(8,15),(8,15),(8,15)]
pl=m2(L)
def unip(p):
 terms=p.to_dict()
 return fmpz_poly([terms.get((0,i),0)for i in range(max(int(m[1])for m in terms)+1)])

nums=[r[1]*r[2]-r[0]*r[3],r[2]**2-r[1]*r[3]]
dm=r[1]**2-r[0]*r[2]
rg=dm.gcd(nums[0]).gcd(nums[1])
assert rg.is_constant()
U0=x*(S-1)*P0
rr0n=(S-2)*f(x)+2*x*(x-1)*(x-S)
rr1n=-(3*S-7)*x*(x-1)*(x-2)
Wnum=rhoN*W0.subs(v,0)+U0*W0.diff(v)
cc,cr=div((S-2)*U0**2-U0*rhoN*rr0n,x*x*(x-1),x)
kk,kr=div(U0*rhoN*rr1n-3*(S-2)**2*x*rhoN*Wnum,x*x*(x-1),x)
assert all(Poly(z,S,t,domain=QQ).rem(Poly(L,S,t,domain=QQ)).is_zero for z in (Poly(cr,x).nth(0),Poly(cr,x).nth(1),Poly(cr,x).nth(2),Poly(kr,x).nth(0),Poly(kr,x).nth(1),Poly(kr,x).nth(2)))
def coe(py):
 P=Poly(py,x,S,t,domain=QQ).clear_denoms(convert=True)[1].primitive()[1].as_expr()
 return [m2(Poly(P,x).nth(i))for i in range(6)]
cc,kk=coe(cc),coe(kk)
snum,pnum=nums
hh=[ctx.from_dict({(0,0):1}),snum]
for i in range(2,5):
 hh.append(snum*hh[-1]-pnum*dm*hh[-2])
BD=sum((cc[i]*kk[j]-cc[j]*kk[i])*pnum**j*hh[i-j-1]*dm**(5-i)for i in range(1,6)for j in range(i))
assert tuple(BD.degrees())==(80,140)
Bord, rord=divmod(BD,m2((S-1)*(S-2)))
assert rord.is_zero() and tuple(Bord.degrees())==(78,140)

G1=m2(A-2*B);G2=m2(A-704*t**5)
from flint import fmpz_mod_poly_ctx
F1=unip(G1);F2=unip(G2)
tpoly=fmpz_poly([0,1])
def quotzero(a,b):
 q,r=divmod(a,b);assert r.is_zero()
 return q

# Every formal cofactor vanishing can only occur on the two small scale fields.
rp=[unip(ri.resultant(pl,'S'))for ri in r]
rg=rp[0].gcd(rp[1]).gcd(rp[2]).gcd(rp[3])
assert quotzero(rg,F1**2*F2**3).degree()==0
b1=cancel(BB[0].subs(x,1));b2=cancel(BB[1].subs(x,1))
v1=s.fraction(b1)[0];v2=s.fraction(b2)[0]
assert s.cancel(s.gcd(v1,v2)/(S-1)) in (1,-1)

out=unip(Bord.resultant(pl,'S'))
assert out.degree()==831
resq=quotzero(out,tpoly**11*F1**19*F2**42)
parts={a.degree():(a,b)for a,b in resq.factor()[1]}
assert set(parts)=={52,60,103} and [parts[i][1]for i in (52,60,103)]==[1,6,1]
Q52,Q60,Q103=[parts[d][0]for d in (52,60,103)]
def red(p,f):
 C=fmpz_mod_poly_ctx(p)
 return C([int(v) for v in f.coeffs()])
for p,q in ((173,Q52),(257,Q60),(499,Q103)):
 b=red(p,q);assert b.degree()==q.degree() and b.is_irreducible()
print('Active quadratic paired distinct receivers: exact cofactor and degree-831 square projections.')

# The exact scale classes for a canceled physical pole.
ctx3=fmpz_mpoly_ctx.get(('S','t','x'),'lex')
def m3(p):return ctx3.from_dict({m:int(c)for m,c in Poly(p,S,t,x,domain=QQ).terms()})
Res=m3(rhoN).resultant(m3(P0),'x')
cPole=ctx.from_dict({(int(i),int(j)):int(v) for (i,j,k),v in Res.to_dict().items()})
ppole=unip(cPole.resultant(pl,'S'))
assert ppole.degree()==110
left=quotzero(ppole,F1**3*F2**3*Q60)
Q20=next(a for a,m in left.factor()[1] if a.degree()==20)
assert quotzero(left,Q20).degree()==0
b=red(43,Q20);assert b.degree()==20 and b.is_irreducible()

def fs(p,t0,mp):
 C=fmpz_mod_poly_ctx(p)
 cc=[0]*(int(mp.degrees()[0])+1)
 for (i,j),c in mp.to_dict().items():cc[int(i)]+=int(c)*pow(t0,int(j),p)
 return C(cc)
def place(p,t0,q):
 b=red(p,q);assert b.degree()==q.degree() and b(t0)==0 and b.derivative()(t0)!=0
 assert t0!=0 and int(A.subs(t,t0))%p!=0
def char0(f):
 return Poly.from_list([int(a)for a in reversed(f.coeffs())],t)
assert char0(F1).is_irreducible and char0(F2).is_irreducible
assert Poly(L.subs(S,1),t,domain=QQ).rem(char0(F1)).is_zero
assert Poly(Poly(L,S).nth(4),t,domain=QQ).rem(char0(F2)).is_zero
for p,t0,q,n1 in ((17,1,F1,True),(23,5,F2,False)):
 place(p,t0,q)
 C=fmpz_mod_poly_ctx(p);Y=C.gen();ls=fs(p,t0,pl)
 if n1:
  ls,rem=divmod(ls,Y-1);assert rem==0
 assert ls.degree()==3
 assert ls.gcd(fs(p,t0,cPole)).degree()==0
 assert ls.gcd(fs(p,t0,Bord)).degree()==0
 g=ls
 for ri in r:g=g.gcd(fs(p,t0,ri))
 assert g.degree()==0

# Q20 only has the exact pole at the intrinsically old x=1.
p=17;t0=16;place(p,t0,Q20)
C=fmpz_mod_poly_ctx(p);Y=C.gen();ls=fs(p,t0,pl)
assert ls.degree()==4 and ls.gcd(fs(p,t0,cPole))==Y-13 and ls.derivative()(13)!=0
Cexpr=sum(int(v)*S**int(i)*t**int(j)for (i,j),v in cPole.to_dict().items())
for f in (L,Cexpr):
 pS=Poly(f,S);sn=7*A+16*B;sd=15*A
 num=sum(pS.nth(i)*sn**i*sd**(pS.degree()-i)for i in range(pS.degree()+1))
 assert Poly(num,t,domain=QQ).rem(char0(Q20)).is_zero

# Q60 is genuinely canceled at its unique candidate S in both projections.
p=37;t0=18;place(p,t0,Q60)
C=fmpz_mod_poly_ctx(p);Y=C.gen();ls=fs(p,t0,pl)
assert ls.degree()==4 and ls.derivative()(3)!=0
assert ls.gcd(fs(p,t0,cPole))==ls.gcd(fs(p,t0,Bord))==Y-3
iv=lambda z:pow(int(z)%p,-1,p)
aa=int(A.subs(t,t0))%p;bb=int(B.subs(t,t0))%p
ss=3
rh=(-3*ss-5+16*bb*iv(aa))*iv(12*(ss-1))%p
assert rh==26 and rh not in (0,1,2,ss)
def subSX(z):
 q=Poly(z,x)
 return C([int(q.nth(i).subs({S:ss,t:t0}))for i in range(q.degree()+1)])
G,rem=divmod(subSX(P0)*iv(12*aa),Y-rh)
assert rem==0 and G.degree()==2 and G(1)==1
RR=[subSX(q)for q in (ra0,ra1)]
RP=[]
for ai in RR:
 lp0,rem=divmod(Y*ai-ai(1)*G,Y-1);assert rem==0 and lp0.degree()<=2
 RP.append((rh-1)*lp0+ai(1)*G)
cross=RR[1](rh)*RP[0]-RR[0](rh)*RP[1]
lin,rem=divmod(cross,Y-rh);assert rem==0 and lin.degree()==1
zz=int(-lin[0]/lin[1])
assert zz==22 and zz not in (0,1,2,ss,rh)
ii=next(i for i in range(2)if RR[i](rh)!=0)
uy=RP[ii](zz)/(G(zz)*RR[ii](rh));assert uy!=0
vy=rh*rh/uy;vz=zz*G(zz)
r0=Y*Y*(2-Y)+2*Y*(Y-1)*(Y-ss)*iv(ss-2)
r1=-(3*ss-7)*Y*(Y-1)*(Y-2)*iv(2*(ss-2)**2)
W=lambda x,v:x**5-5*(ss+3)*x**4*iv(4)+5*(2+3*ss)*x**3*iv(3)-5*ss*x*x+(x*x-(11+5*ss)*x*iv(4)+7*iv(6)+5*ss*iv(2))*v
c=lambda x,v:v*v-v*r0(x)
k=lambda x,v:v*r1(x)-3*x*W(x,v)*iv(2)
assert int(c(rh,vy)*k(zz,vz)-c(zz,vz)*k(rh,vy))==35
print('Active quadratic paired distinct receivers: rank loss impossible and all physical canceled poles excluded.')

# Q52 lies at both zero-head coefficients over characteristic zero, not merely modulo 89.
pp=[m2(Poly(P0,x).nth(i))for i in range(4)]
C0=pp[0]*dm**2-pp[2]*pnum*dm-pp[3]*snum*pnum
C1=pp[1]*dm**2+pp[2]*snum*dm+pp[3]*(snum**2-pnum*dm)
for h,dg in ((C0,373),(C1,377)):
 u=unip(h.resultant(pl,'S'))
 assert u.degree()==dg and divmod(u,Q52)[1].is_zero()
p=89;t0=83;place(p,t0,Q52)
C=fmpz_mod_poly_ctx(p);Y=C.gen();ls=fs(p,t0,pl)
assert ls.degree()==4 and ls.derivative()(81)!=0
assert ls.gcd(fs(p,t0,Bord))==ls.gcd(fs(p,t0,C0))==ls.gcd(fs(p,t0,C1))==Y-81

# Q103 uniquely recovers the two regular receiver clocks at the selected place.
p=47;t0=31;place(p,t0,Q103)
C=fmpz_mod_poly_ctx(p);Y=C.gen();ls=fs(p,t0,pl)
assert ls.degree()==4 and ls.gcd(fs(p,t0,Bord))==Y-19
sr=nS=19
assert fs(p,t0,dm)(nS)!=0
q=(Y*Y-fs(p,t0,snum)(nS)*Y/fs(p,t0,dm)(nS)+fs(p,t0,pnum)(nS)/fs(p,t0,dm)(nS))
assert sorted((int(x),m)for x,m in q.roots())==[(11,1),(25,1)]
print('Active quadratic paired distinct receivers: both spurious regular fields excluded and the remaining degree-103 clock pair recovered.')
#!/usr/bin/env python3
# Exact scale field, paired paid-frame reconstruction, and two finite good-place checks.
from flint import fmpz_mod_poly_ctx
from itertools import permutations
from collections import Counter
iv=lambda a:pow(int(a)%P,-1,P); n=lambda a:int(a)%P
f=lambda x:x*x*(2-x)
wh=lambda x:x*x*(x-1)*(3*x-7)*iv(3)
def beta(x,v):return [x,x*x,x**3,v,x**4+(x-1)*v*iv(5)]
def gg(x,v):return [(x*x-v)*iv(2),(x**3-v)*iv(3),(x**4+(x-2)*v)*iv(4),(1-x)*v,(x**5+v*(x*x+x-3))*iv(5)]
def lag(nodes,vals):
 v=zero
 for a,z in zip(nodes,vals):
  p=C(z)
  for u in nodes:
   if u!=a:p=p*(X-u)*iv(a-u)
  v+=p
 return v
def setup(S):
 J=(X-1)*(X-2)*(X-S)
 ps=[(1,1),(2,-4),(2,0),(S,n(f(S))),(S,0)]
 hh=[0,0,n(-4*iv(3)),n(wh(S)),n(-S**3*(3*S*S-15*S+20)*iv(12))]
 bs=[beta(*p)for p in ps]
 M=[[n(b[i]) for b in bs]+[int(i==j)for j in range(5)]for i in range(5)]
 for i in range(5):
  k=next(k for k in range(i,5)if M[k][i]); M[i],M[k]=M[k],M[i]
  M[i]=[n(a*iv(M[i][i]))for a in M[i]]
  for k in range(5):
   if k!=i:M[k]=[n(a-M[k][i]*b)for a,b in zip(M[k],M[i])]
 M=[row[5:] for row in M]
 interp=lambda L:[n(sum(L[i]*M[i][j]for i in range(5)))for j in range(5)]
 dot=lambda a,b:sum(u*v for u,v in zip(a,b))
 dp=interp([(a-1)*b for a,b in ps])
 W=lambda x,v:dot(dp,gg(x,v))
 ev=lambda A,x: A(x) if isinstance(A,type(X)) else n(A)
 assert all(n(W(*p))==w for p,w in zip(ps,hh))
 co=[interp([a**5 for a,b in ps]),interp([a*a*b for a,b in ps]),interp(hh)]
 sf=[lambda x:x**6*iv(6),lambda x:0*x,lambda x:0*x]
 F=[lambda x,v:x**5,lambda x,v:x*x*v,W]
 Lv=[]; Pv=[]; A=[]; B=[]
 for i in range(3):
  I=lambda x,v:dot(co[i],gg(x,v))
  L0=[-1,3,0][i];LS=n((I(S,0)-sf[i](S))*iv(hh[-1]))
  L=L0+(LS-L0)*(X-2)*iv(S-2)
  m=[1,2,S]; av=[1,-4,n(f(S))]; wv=[hh[0],hh[1],hh[3]]
  V=lag(m,[n((I(a,b)-sf[i](a)-L(a)*w0)*iv(b))for a,b,w0 in zip(m,av,wv)])
  cs=lambda x,v:I(x,v)-sf[i](x)-W(x,v)*L-v*V
  a=cs(X,0);b=cs(X,1)-a
  A.append(a);B.append(b);Lv.append(L);Pv.append(V)
 assert 6*A[0]+A[1]-A[2]==0 and 6*B[0]+B[1]-B[2]==J
 R0=lag([0,1,2,S],[0,1,-4,n(f(S))])
 R1=lag([0,1,2,S],[0,0,0,n(3*S*wh(S)*iv(2*f(S)))])
 Delta=lambda x,v:(x-1)*v-dot(dp,beta(x,v))
 def E(i,x,v,z): return F[i](x,v)-dot(co[i],beta(x,v))-ev(Lv[i],z)*Delta(x,v)
 return J,W,Lv,Pv,A,B,R0,R1,Delta,E

from flint import fq_default_ctx, fq_default_poly_ctx
from functools import reduce
from math import lcm
def det(m):
 return sum(((-1)**sum(p[i]>p[j]for i in range(len(p))for j in range(i+1,len(p))) *
  reduce(lambda a,b:a*b,(m[i][j]for i,j in enumerate(p)),Z(1))
             for p in permutations(range(len(m)))),zero)

def reduce_rows(rows):
 n=0
 for i in range(3):
  indices=[l for l in range(n,4) if rows[l][i]!=0]
  if not indices:continue
  l=indices[0];rows[l],rows[n]=rows[n],rows[l]
  u=rows[n][i];rows[n]=[q/u for q in rows[n]]
  for h in range(4):
   if h!=n:
    q=rows[h][i];rows[h]=[a-q*b for a,b in zip(rows[h],rows[n])]
  n+=1
 return n,rows


def go(p,tt,S,y,z):
 global P,C,Z,X,zero
 P=p;C=fmpz_mod_poly_ctx(p);Z=C;X=C.gen();zero=C(0)
 D5=C([-1,20,-120,300,-330,132]);aa=n(D5(2*tt));bb=n(D5(tt))
 al=n((3*aa*S*S+9*aa*S-4*aa-16*bb)*iv(12*aa*(S-1)))
 m=2*iv(3)+(X-2)*(2*aa+4*bb)*iv(3*aa)+al*(X-1)*(X-2)
 PP=-4*X*D5.compose(tt*X)*iv(3*aa)
 J,W,L,Pv,A,B,R0,R1,Delta,E=setup(S)
 DD=X-n((3+S)*iv(4)-al)
 assert m+X*(W(X,1)-W(X,0))==(X-2)*(X-S)*DD
 NN,rem=divmod(PP-X*W(X,0),(X-2)*(X-S));assert rem==0
 vy,vz=n(NN(y)*iv(DD(y))),n(NN(z)*iv(DD(z)))
 wy,wz=n(W(y,vy)),n(W(z,vz))
 ky,kz=n(vy*R1(y)-3*y*wy*iv(2)),n(vz*R1(z)-3*z*wz*iv(2))
 assert ky!=0
 k=n((vy*vy-vy*R0(y))*iv(ky))
 RR=R0+k*R1;q=-3*k*X*iv(2)
 dy=n(Delta(y,vy));dz=n(Delta(z,vz))
 assert dy!=0 and dz!=0
 assert vy!=0 and vz!=0 and k!=0
 assert n(vy*vy-vy*RR(y)-q(y)*wy)==0 and n(vz*vz-vz*RR(z)-q(z)*wz)==0
 li=[n((a(y)+vy*b(y))*iv(vy*J(y)))for a,b in zip(A,B)]
 mat=[]
 for i,l in enumerate(li):
  ey=E(i,y,vy,X);ez=E(i,z,vz,X)
  assert n((A[i]+vz*(B[i]-l*J))(z))==0
  mat.append([B[i]-l*J,ey,ez,A[i]])
 mark=(X-2)*(X-S)
 mat.append([mark*DD,X*dy,X*dz,-mark*NN])
 D10=det(mat)
 cut=X*(X-1)*(X-2)**2*(X-S)**2*(X-y)*(X-z)
 R,rem=divmod(D10,cut)
 assert rem==0 and D10.degree()==10 and R.degree()==2 and R.monic()==X**2+4*X+10 and R.is_irreducible()
 dq=lcm(*(a.degree()for a,m in R.factor()[1])); Fq=fq_default_ctx(p,dq,var='u'); Zq=fq_default_poly_ctx(Fq)
 lf=lambda P: Zq([Fq(int(P[i]))for i in range(P.degree()+1)])
 for x,v0 in [(0,0),(1,1),(y,vy),(z,vz)]:
  rank,rx=reduce_rows([[Fq(int(a(x)))for a in row]for row in mat])
  assert rank==3 and [-rx[i][3]for i in range(3)]==[Fq(v0),Fq(0),Fq(0)]
 roots=lf(R).roots()
 assert len(roots)==2 and all(mu==1 for x,mu in roots)
 for x,mu in roots:
  rank,rx=reduce_rows([[lf(a)(x)for a in row]for row in mat])
  assert rank==3 and rx[3][3]==0
  v,TY,TZ=[-rx[i][3]for i in range(3)]
  WW=lf(W(X,0))(x)+lf(W(X,1)-W(X,0))(x)*v+TY*Fq(dy)+TZ*Fq(dz)
  assert v*v-v*lf(RR)(x)-lf(q)(x)*WW!=0
go(47,31,19,11,25)
go(47,31,19,25,11)
print('Active quadratic paired distinct receivers: both residual tenth clock roots fail the original square in both orders.')
