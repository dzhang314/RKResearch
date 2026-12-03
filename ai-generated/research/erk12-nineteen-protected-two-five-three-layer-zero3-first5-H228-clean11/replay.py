#!/usr/bin/env python3
"""Exact H228 factor, triangular residue recovery, and actual clean11 exit."""
import sympy as s
X,r,s0,y,W=s.symbols('X r s0 y W')
R=s.Rational;f=s.factor
alpha=(3-4*r)/(2*(r-1))
D=f((10*X*X-12*X+3)/4+alpha*(X-R(1,2))*(X-1))
d0=D.subs(X,0)
rho=R(1,2)-X/3
B=R(1,4)-X*X/2
T=-(X-R(1,2))*(X-R(1,4))
v=lambda c,k:[x**k for x in c]
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
def rhs(x,d):
  return s.Matrix([x,x*x/2+d,x**3/3+rho.subs(X,x)*d,
      x**4/4+B.subs(X,x)*d,(x-R(1,2))*d/2,T.subs(X,x)*d])
mat=lambda c,d:s.Matrix([v(c,k) for k in range(4)]+[d,[x*y for x,y in zip(c,d)]])
w=lambda c,row,x:f(dot(v(c,4),row)-x**5/5)
z=lambda c,d,row,x:f(dot([g*g*m for g,m in zip(c,d)],row)-R(5,2)*w(c,row,x))
c=[R(0),R(1,2),R(0),R(1),R(1)]
d=[0,-R(1,8),d0,R(1,4),0]
rows=[[],[R(1,2)],[-2*d0,2*d0],[-R(1,2)-1/(4*d0),R(3,2),1/(4*d0)],
  [R(1,6)-1/(24*d0),R(2,3),1/(24*d0),R(1,6)]]
for i in range(1,5):
 assert all(f(e)==0 for e in mat(c[:i],d[:i])*s.Matrix(rows[i])-rhs(c[i],d[i]))
assert w(c[:4],rows[4],R(1))==R(1,120)
assert f(dot([g*g*m for g,m in zip(c[:4],d[:4])],rows[4]))==R(1,48)

row6=mat(c,d).gauss_jordan_solve(rhs(r,D.subs(X,r)))[0].applyfunc(f)
rows.append(list(row6))
c.append(r);d.append(f(D.subs(X,r)))
B3=f(s.interpolate([(c[i],f(z(c[:i],d[:i],rows[i],c[i])/d[i])) for i in [1,2,3,5]],X))
clean7=(mat(c,d).inv()*rhs(r,0)).applyfunc(f)
rows.append(list(clean7));c.append(r);d.append(R(0))
W7=w(c[:6],rows[6],r)
mat8=mat(c,d).col_join(s.Matrix([[x*x*dd-R(5,2)*x**4 for x,dd in zip(c,d)]]))
row8=(mat8.inv()*rhs(X,D).col_join(s.Matrix([B3*D-X**5/2]))).applyfunc(f)
Wraw=f(w(c,row8,X))
vv=[w(c[:i],row,c[i]) for i,row in enumerate(rows)]
sv=[f(dot(row,v(c[:i],5))-c[i]**6/6) for i,row in enumerate(rows)]
D1=s.Poly(D,X).nth(1);D2=s.Poly(D,X).nth(2)
tv=[f(dot(row,[z**3*dd for z,dd in zip(c[:i],d[:i])])-D1*vv[i]-D2*sv[i]) for i,row in enumerate(rows)]
lv=[f(dot(row,vv[:i])) for i,row in enumerate(rows)]
S,T4,Lw=[f(s.interpolate([(c[j],a[j]/vv[j]) for j in [4,6]],X)) for a in [sv,tv,lv]]
Y=s.Dummy()
nodes=[R(0),R(1,2),R(1),r,s0]
aa=[]
for j in nodes:
    pn=s.Poly(s.prod((Y-h)/(j-h) for h in nodes if h!=j),Y)
    aa.append(f(sum(pn.nth(k)*(y**(k+1)/(k+1)+(W if k==4 else 0)) for k in range(5))))
GW=f(s.interpolate([(0,vv[2]/d[2]),(1,(vv[3]-vv[4])/d[3]),(r,(vv[5]-vv[6])/d[5])],X))
da=aa[1]*d[1];ds=aa[4]*D.subs(X,s0)
H3=lambda x:x*(x-1)*(x-r)
JH=s.integrate(s.prod(Y-j for j in nodes),Y).subs(Y,y)
gS=f(JH+(S.subs(X,y)-sum(nodes))*W)
gT=f((T4+D1+D2*S).subs(X,y)*W-(1+r)*R(5,2)*W-da*H3(R(1,2))-ds*H3(s0))
gL=f(Lw.subs(X,y)*W-sum(z*w0 for z,w0 in zip(aa,[0,vv[1],vv[4],vv[6],Wraw.subs(X,s0)]))
              -s.Poly(GW,X).nth(2)*R(5,2)*W+da*GW.subs(X,R(1,2))+ds*GW.subs(X,s0))
lin=lambda g,h:f(g.subs(W,0)*s.diff(h,W)-h.subs(W,0)*s.diff(g,W))

cut=y*y*(y-r)*(y-1)
A=f(lin(gS,gT)*24*(r-1)*(6*r*r-15*r+10)/cut)
B=f(-lin(gS,gL)*12*(6*r*r-15*r+10)/(cut*(y-s0)))
C=f(lin(gT,gL)*40*(r-1)*(6*r*r-15*r+10)/cut)

P2=f((-A.subs(s0,y)/(y-r)).subs(y,s0))
lead=f(s.diff(gS,W))
const0=gS.subs(W,0)
Y0=f(-lead.subs(y,0)/s.diff(lead,y))
J0=f(const0.subs(y,Y0))
F0=s.fraction(J0)[0]
W9=f(-gS.subs({W:0,y:s0})/lead.subs(y,s0))
sp=f(D.subs(X,s0)*H3(s0))
lp=f(W9-Wraw.subs(X,s0)+D.subs(X,s0)*GW.subs(X,s0))
mix=f(sp*gL+lp*gT)
d10=f(lin(gS,mix))
dn=f(d10/(y*y*(y-1)*(y-r)))

Num=s.fraction(dn)[0]
fa=s.factor_list(Num)[1]
K=next(g for g,e in fa if s.degree(g,y)==3)
quot=s.div(K,y-s0,y)
Q2,r0=quot

import flint
t=s.symbols('t')
Q0=6*r*r-15*r+10
LB=f(Q0*s.diff(gS,W))
JB=f(-120*Q0*gS.subs(W,0))
WK=r**3*Q0
D5=lambda z:132*z**5-330*z**4+300*z**3-120*z*z+20*z-1
dco=(r-1)*WK
Rd=r*D5(r*t)-WK*D5(t)
def scale_poly(v):
  z0=LB.subs(y,v)
  w0=JB.subs(y,v)
  return s.Poly(dco*(z0*v*D5(t*v)-w0*D5(t))-(v-1)*w0*Rd,r,s0,y,t).clear_denoms(convert=True)[1].primitive()[1].as_expr()
F0,G0=scale_poly(s0),scale_poly(y)

f1,rem=s.div(G0,y*(y-1)*(y-r),y)
assert rem==0
F1=s.Poly(f1.subs(y,s0),r,s0,y,t).primitive()[1].as_expr()
G1,rem=s.div(f1-f1.subs(y,s0),y-s0,y)
assert rem==0
G1=s.Poly(G1,r,s0,y,t).primitive()[1].as_expr()


import hashlib

assert s.degree(K,r)==7 and s.degree(K,s0)==4 and s.degree(K,y)==3
rem0=f(r0/P2)
assert s.fraction(rem0)[1]==1
assert (s.degree(Q2,r),s.degree(Q2,s0),s.degree(Q2,y))==(7,5,2)
assert all(s.degree(v,t)==5 for v in (F1,G1))

def mpoly(z,ctx):
    return ctx.from_dict({kk:int(v) for kk,v in s.Poly(z,r,s0,y,t).terms()})
ctx=flint.fmpz_mpoly_ctx.get(('r','s','x','t'),'lex')
A,B,XX,SS=(mpoly(z,ctx) for z in (F1,G1,Q2,P2))
vr,vs,vx,vt=ctx.gens()
Q0m=6*vr**2-15*vr+10
C0=A.resultant(B,'t')
cc,Ft=C0.factor()
small={str(f0):e for f0,e in Ft if f0.degrees()[0]<3}
assert small=={'r':20,'r - 1':10,'6*r^2 - 15*r + 10':10}
g,e=next((f0,e) for f0,e in Ft if f0.degrees()[0]>=3)
assert e==1 and g.degrees()==(30,20,15,0)
assert C0==ctx.constant(cc)*g*vr**20*(vr-1)**10*Q0m**10

Xres=XX.resultant(g,'x')
assert Xres.degrees()==(165,115,0,0)
cc,fx=Xres.factor()
assert len(fx)==1 and fx[0][1]==1
Rres=SS.resultant(fx[0][0],'s')
cc,fr=Rres.factor()
R228=next(v for v,e in fr if v.degrees()[0]==228 and e==1)
R12=next(v for v,e in fr if v.degrees()[0]==12 and e==5)
H12=(139968*vr**12-1662120*vr**11+8906112*vr**10-28390446*vr**9+59742522*vr**8
     -87019311*vr**7+89454232*vr**6-65008265*vr**5+33055699*vr**4
     -11608715*vr**3+2835575*vr*vr-500250*vr+55000)
assert R12==H12
assert Rres==ctx.constant(cc)*R228*H12**5*(2*vr-3)**25*(6*vr-5)**30*(
       9*vr*vr-23*vr+15)**25*(3*vr*vr-2*vr-2)**30*(vr-1)**52*vr**90
dg=hashlib.sha256(''.join(f'{key[0]}:{value}\n' for key,value in R228.terms()).encode()).hexdigest()
assert dg=='7b5cd02e341ea3f4348ad940af77bacff8465bafdc9bce0070f3f24c44cb9893'

# The exact nested resultants provide the genuine triangular projection rows.
class Arit:
 def __init__(self,mod,prime):
  self.m=mod;self.p=prime;self.zero=flint.nmod_poly([],prime);self.one=self.fromint(1)
  self.r=flint.nmod_poly([0,1],prime)
 def fromint(self,z):return flint.nmod_poly([int(z)%self.p],self.p)
 def add(self,a,b):return (a+b)%self.m
 def mul(self,a,b):return (a*b)%self.m
 def inv(self,a):
  g,u,_=a.xgcd(self.m)
  if g.degree()!=0:raise ValueError('nonunit gcd degree '+str(g.degree()))
  return (u/g[0])%self.m
 def addp(self,a,b):
  n=max(len(a),len(b)); c=[self.zero]*n
  for i in range(n):c[i]=self.add(a[i] if i<len(a) else self.zero,b[i] if i<len(b) else self.zero)
  return self.trim(c)
 def trim(self,a):
  while a and a[-1].is_zero():a.pop()
  return a
 def divrem(self,a,b):
  a=a.copy(); c=self.inv(b[-1]); out=[self.zero]*max(0,len(a)-len(b)+1)
  while len(a)>=len(b) and a:
   k=len(a)-len(b); j=self.mul(a[-1],c); out[k]=j
   for i,z in enumerate(b):a[k+i]=self.add(a[k+i],-self.mul(j,z))
   self.trim(a)
  return self.trim(out),a
 def learn(self,a,b):
  # Remainder of the second polynomial against a genuine prior quadratic.
  c=self.divrem(b,a)[1]
  if len(c)!=2:raise ValueError('not a linear remainder, degree '+str(len(c)-1))
  return self.mul(-c[0],self.inv(c[1]))
 def eval_poly(self,g,known,var):
  ts=[(tuple(map(int,ex)),int(co)%self.p) for ex,co in g.terms()]
  if not ts:return []
  degs=[max(kk[j] for kk,c in ts) for j in range(4)]
  powers=[]
  for j in range(4):
   l=[self.one]
   if j!=var:
    for i in range(degs[j]):
     l.append(self.mul(l[-1],known[j]))
   powers.append(l)
  cc=[self.zero]*(degs[var]+1)
  for ex,k in ts:
   if not k:continue
   w=self.one
   for j,i in enumerate(ex):
    if j!=var and i:w=self.mul(w,powers[j][i])
   cc[ex[var]]=self.add(cc[ex[var]],w*k)
  return self.trim(cc)
 def evaluate(self,poly,x):
  a=self.zero
  for c in reversed(poly):a=self.add(self.mul(a,x),c)
  return a


pp=181
mm=[0]*229
for key,co in R228.terms():mm[int(key[0])]=int(co)%pp
mod=flint.nmod_poly(mm,pp);assert mod.degree()==228
a=Arit(mod,pp)
rr=a.r
P2m=a.eval_poly(SS,{0:rr},1)
assert len(P2m)==3
R2m=a.eval_poly(fx[0][0],{0:rr},1)
ss=a.learn(P2m,R2m);assert a.evaluate(P2m,ss).is_zero()
K2m=a.eval_poly(XX,{0:rr,1:ss},2)
assert len(K2m)==3
R1m=a.eval_poly(g,{0:rr,1:ss},2)
xx=a.learn(K2m,R1m);assert a.evaluate(K2m,xx).is_zero()
am=a.eval_poly(A,{0:rr,1:ss,2:xx},3)
bm=a.eval_poly(B,{0:rr,1:ss,2:xx},3)
assert len(am)==len(bm)==6
assert not a.inv(am[-1]).is_zero() and not a.inv(bm[-1]).is_zero()
a1,b1=am,bm
while b1:a1,b1=b1,a.divrem(a1,b1)[1]
assert len(a1)==2
tt=a.mul(-a1[0],a.inv(a1[1]))
assert a.evaluate(am,tt).is_zero() and a.evaluate(bm,tt).is_zero()
print('universal residue r,s,x,t recovered',flush=True)

def c(z):
    n,d=s.fraction(z)
    return a.fromint(n)*pow(int(d)%pp,-1,pp)%a.m
def prod(*f):
    z=a.one
    for u in f:z=a.mul(z,u)
    return z
def shift(u,k):
    return [a.zero]*k+u
def plus(*p):
    z=[]
    for u in p:z=a.addp(z,u)
    return z
def scale(k,p):
    return a.trim([a.mul(k,u) for u in p])
def mp(u,v):
    if not(u and v):return []
    out=[a.zero]*(len(u)+len(v)-1)
    for i,z in enumerate(u):
     for j,k in enumerate(v):
      out[i+j]=a.add(out[i+j],a.mul(z,k))
    return a.trim(out)
def val0(f,**vals):
    pp0=s.Poly(f,r,s0,y)
    out=a.zero
    for powers,c0 in pp0.terms():
     v0=c(c0)
     for j,k in enumerate(powers):
      if k:v0=prod(v0,vals[str((r,s0,y)[j])]**k%a.m)
     out=a.add(out,v0)
    return out
def qval(f,**vals):
    n,d=s.fraction(s.cancel(f))
    return prod(val0(n,**vals),a.inv(val0(d,**vals)))
def pol(f):
    # Rational coefficients in r,s, no y-dependent denominators in a true receiver.
    deg=s.degree(s.fraction(s.cancel(f))[0],y)
    np,dp=s.fraction(s.cancel(f))
    assert not dp.has(y)
    dn=a.inv(val0(dp,r=rr,s0=ss))
    out=[a.zero]*(deg+1)
    for (i,),co in s.Poly(np,y).terms():
     out[i]=prod(dn,val0(co,r=rr,s0=ss))
    return a.trim(out)
def parts(g):
    return pol(g.subs(W,0)),pol(s.diff(g,W))
def fval(g,zz,wv):
    h,j=parts(g)
    return a.add(a.evaluate(h,zz),prod(a.evaluate(j,zz),wv))
def cval(g, zz):
    h,j=parts(g)
    return -prod(a.evaluate(h,zz),a.inv(a.evaluate(j,zz)))%a.m

wp=c(s.Rational(1,120))
wh_r=prod(rr**3%a.m, (6*rr*rr-15*rr+10)%a.m)
wh_s=120*cval(gS,ss)%a.m
wh_x=120*cval(gS,xx)%a.m
ws=prod(wh_s,wp);wx=prod(wh_x,wp)
def FP(x):
    return (132*x**6-330*x**5+300*x**4-120*x**3+20*x*x-x)%a.m
def DP(x):
    return (132*x**5-330*x**4+300*x**3-120*x*x+20*x-1)%a.m
def JP(x):
    return (c(s.Rational(132,7))*x**7-55*x**6+60*x**5-30*x**4+c(s.Rational(20,3))*x**3-c(s.Rational(1,2))*x*x)%a.m
dscale=DP(tt)
assert not dscale.is_zero()
C0=prod(rr,DP(prod(tt,rr)))-prod(wh_r,dscale)
etaD=prod(C0,a.inv(prod(rr-1,wh_r)))
Bpol=[(dscale-etaD)%a.m,etaD]
Wnum=[a.zero]+[prod(wp,c(v),tt**k%a.m) for k,v in enumerate([-1,20,-120,300,-330,132])]
for z,rh in [(a.one,a.one),(rr,wh_r),(ss,wh_s),(xx,wh_x)]:
 assert (a.evaluate(Wnum,z)-prod(wp,rh,a.evaluate(Bpol,z))).is_zero()
print('true original scale ratios verified',flush=True)

# Current definitions \(aa\) are the five baseline scalar group formulas.
def hom(g):
    p0,p1=parts(g)
    return plus(mp(p0,Bpol),mp(p1,Wnum))
beta=[hom(g0) for g0 in aa]
Ls=[qval(s.prod((y-h)/(j-h) for h in nodes if h!=j),r=rr,s0=ss,y=xx) for j in nodes]
dhalf=qval(D.subs(X,R(1,2)),r=rr,s0=ss)
ds=qval(D.subs(X,s0),r=rr,s0=ss)
hs=qval(H3(s0),r=rr,s0=ss);hh=qval(H3(R(1,2)),r=rr,s0=ss)
Gh=qval(GW.subs(X,R(1,2)),r=rr,s0=ss);Gs=qval(GW.subs(X,s0),r=rr,s0=ss)
w8=qval(Wraw.subs(X,s0),r=rr,s0=ss)
sp=prod(ds,hs);lp=(ws-w8+prod(ds,Gs))%a.m
hs0=qval(s.prod(y-j for j in nodes),r=rr,s0=ss,y=xx)
bind=a.inv(hs0); inv_sp=a.inv(sp)
tx=(prod(Ls[1],dhalf,hh)+prod(Ls[4],ds,hs))%a.m
clocks=[a.zero,c(R(1,2)),a.one,rr,ss]
wold=[a.zero,qval(vv[1],r=rr,s0=ss),wp,prod(wp,wh_r),w8]
lx0=a.zero
for lj,wj in zip(Ls,wold):lx0=a.add(lx0,prod(lj,wj))
lx=(lx0-prod(dhalf,Ls[1],Gh)-prod(ds,Ls[4],Gs)-wx)%a.m
Kx=scale(bind,hom(gS))
Ks=scale(-inv_sp,plus(hom(gT),scale(tx,Kx)))
Cg=plus(hom(gL),scale(-lp,Ks),scale(lx,Kx))

# Actual grade-seven profiles on all five physical clean receivers.
Zy=plus(beta[4],scale(-a.one,Ks),scale(-Ls[4],Kx))
def det4(M):
    import itertools
    out=a.zero
    for p0 in itertools.permutations(range(4)):
        inv=sum(p0[i]>p0[j] for i in range(4) for j in range(i+1,4))
        v0=prod(*(M[i][p0[i]] for i in range(4)))
        out=a.add(out,-v0 if inv%2 else v0)
    return out
J1=[a.zero,a.zero]+[prod(c(v),tt**k%a.m) for k,v in enumerate(
 [R(-1,2),R(20,3),-30,60,-55,R(132,7)],start=2)]
BJF=mp(Bpol,J1)
zp=[a.zero,a.zero,fval(aa[4],ss,ws),a.add(fval(aa[4],xx,wx),prod(fval(gT,xx,wx),inv_sp))]
xs=[a.one,rr,ss,xx]
Ws=[wp,prod(wh_r,wp),ws,wx]
def det_last(last4,v5):
    M=[[w,prod(z,w),prod(z,z,w),JP(prod(tt,z)),v] for z,w,v in zip(xs,Ws,last4)]
    cof=[det4([[row[k] for k in range(5) if k!=j] for row in M]) for j in range(5)]
    cof=[-z if j%2 else z for j,z in enumerate(cof)]
    return plus(*(scale(z,p) for z,p in zip(cof,[Wnum,shift(Wnum,1),shift(Wnum,2),BJF,v5])))
Gz=det_last(zp,Zy)
pref=[a.one]
for x0 in [a.zero,a.one,rr,ss,xx]:pref=mp(pref,[-x0,a.one])

cg,cr=a.divrem(Cg,pref)
gz,gr=a.divrem(Gz,pref)
assert not cr and not gr
assert len(cg)==3 and len(gz)==4
assert not a.inv(cg[-1]).is_zero() and not a.inv(gz[-1]).is_zero()
f0,g0=cg,gz
while g0:f0,g0=g0,a.divrem(f0,g0)[1]
assert len(f0)==1 and not a.inv(f0[0]).is_zero()
print('H228 clean11: actual gL degree2 and Ae8 degree3, whole residue algebra Bezout unit mod181',flush=True)
