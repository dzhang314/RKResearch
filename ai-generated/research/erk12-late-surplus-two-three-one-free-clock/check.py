from pathlib import Path
from collections import Counter
from fractions import Fraction
from math import gcd
from functools import reduce
import contextlib,io
import flint
from flint import fmpz_poly as ZZ, fmpq_poly as Q

# Only the original literal A2, fr, cubic marker and attached integer normalization.
up=Path(__file__).resolve().parent.parent/'erk12-nineteen-protected-two-five-q-first-affine-zero-early-determinant'/'replay.py'
en={}
with contextlib.redirect_stdout(io.StringIO()):
    exec(up.read_text().split('R3=pri(')[0],en)
ctx=en['ctx'];fp=en['fp'];norm=en['pri']
z,r,t,x=ctx.gens()
data={'A2':fp(en['a2']),'fr':fp(en['fr']),'Zq':fp(en['Zq'])}
def coeff(f,j):
 return ctx.from_dict({(*m[:3],0):int(v) for m,v in f.to_dict().items() if m[3]==j})
a,b,c=[coeff(data['A2'],i) for i in (2,1,0)];z0,z1,z2,z3=[coeff(data['Zq'],i) for i in range(4)]
q0=norm(a*a*z0-a*c*z2+b*c*z3);q1=norm(a*a*z1-a*b*z2-a*c*z3+b*b*z3)
gg=q0.gcd(q1);assert gg==z-2 or gg==2-z
rows={'fr':data['fr'],'s0':q0//gg,'s1':q1//gg}
assert [v.degrees() for v in rows.values()]==[(4,4,5,0),(20,11,5,0),(20,10,5,0)]
def equal(q,h):return norm(q)==norm(h) or norm(q)==-norm(h)
def co_r(f,j):
 return ctx.from_dict({(m[0],0,m[2],m[3]):int(v) for m,v in f.to_dict().items() if m[1]==j})
H=norm(co_r(rows['fr'],4));prim=[];small=z-3;zs=3*z-5;Zq=9*z*z-46*z+60
for i in (0,1):
 R=norm(rows['fr'].resultant(rows['s'+str(i)],'r'))
 factor=z**[16,14][i]*(z-2)**5*small**4*zs**4*Zq**4*H**[3,2][i]
 rem,rest=divmod(R,factor);assert not rest;prim.append(norm(rem))
assert [f.degrees() for f in prim]==[(71,0,55,0),(73,0,60,0)]
def D5(y):return 132*y**5-330*y**4+300*y**3-120*y**2+20*y-1
def J4(y):return 66*y**4-132*y**3+84*y*y-18*y+1
P=3*z*z-15*z+20;M=8*D5(z*t)-z*z*P*D5(2*t);I=z*z*P*(z-2)*D5(2*t)-2*M;B=-t*I
def div_exact(q,h):
    v,rest=divmod(q,h);assert not rest;return norm(v)
share={
 's0root':div_exact(I,z-2),
 'smid':div_exact(2*B-M,(z-2)*(4*t-1)*(2*z*t-1)),
 'squart':div_exact(66*B**4-132*B**3*M+84*B**2*M**2-18*B*M**3+M**4,(z-2)**4*J4(2*t)*J4(z*t))}
def tf(tag):return share[tag]
assert [q.degrees() for q in share.values()]==[(4,0,5,0),(3,0,4,0),(12,0,16,0)]
print('two original independent remainders (20,11,5),(20,10,5); regular scale projections (71,55),(73,60); inactive fixed-root factors (4,5),(3,4),(12,16)')
def uni(f):
 d=f.to_dict();return ZZ([int(d.get((i,0,0,0),0)) for i in range(f.degrees()[0]+1)])
def tru(f):return sum((co_r(f,i)*r**i for i in range(f.degrees()[1]+1) if co_r(f,i)%H),ctx.constant(0))
tr={k:tru(f) for k,f in rows.items()}
assert [f.degrees()[1] for f in tr.values()]==[3,10,9]
uz=[]
for i in (0,1):
 R=norm(tr['fr'].resultant(tr['s'+str(i)],'r'))
 uz.append(uni(norm(R.resultant(H,'t'))))
assert [j.degree() for j in uz]==[680,660]
Z=ZZ([0,1]);hquad=3*Z**2-6*Z-4
assert hquad.factor()[1]==[(hquad,1)]
def eq1(a,b):
 return a*b.leading_coefficient()==b*a.leading_coefficient()
for tag,hh in zip(share,[Z**10,Z**8*(Z-1)*hquad,Z**32*(Z-1)**3*hquad**3]):
 uh=uni(norm(tf(tag).resultant(H,'t')));g=uh.gcd(uz[0]).gcd(uz[1]);assert eq1(g,hh)
print('leading r-coefficient H=0 handled separately: degrees 680,660; all three specialized projected gcds matched')
for tag,degrees,pattern in [('s0root',[575,605],Z**128*(Z-4)**5*(Z-2)**25),('smid',[449,472],Z**96*(Z-1)**3*hquad**3*(Z-4)**5)]:
  q=tf(tag);u=[uni(norm(f.resultant(q,'t'))) for f in prim]
  assert [p.degree() for p in u]==degrees
  assert eq1(u[0].gcd(u[1]),pattern)
print('origin and midpoint regular branches: exact univariate degrees 575/605 and 449/472; gcds have only the claimed small factors')
def profiles(f,h):
 d=f.to_dict();ret=[]
 for j in range(f.degrees()[2]+1):
    dic={m[0]:int(c) for m,c in d.items() if m[2]==j}
    pol=ZZ([dic.get(i,0) for i in range(max(dic)+1)]) if dic else ZZ([])
    if not pol:ret.append(None);continue
    v=0
    while True:
      q,r=divmod(pol,h)
      if r:break
      v+=1;pol=q
    ret.append(v)
 return ret
def bound(fa,fb,h):
 a,b=profiles(fa,h),profiles(fb,h);hull=[];slope=lambda v,w:Fraction(w[1]-v[1], w[0]-v[0])
 for j,m in enumerate(a):
    if m is None:continue
    p=(j,m)
    while len(hull)>=2 and slope(hull[-2],hull[-1])>=slope(hull[-1],p):hull.pop()
    hull.append(p)
 assert hull[0][0]==0
 w=[(-slope(i,j),j[0]-i[0]) for i,j in zip(hull,hull[1:])]
 low=(len(b)-1)*a[-1]+sum(n*min(v+s*j for j,v in enumerate(b) if v is not None) for s,n in w)
 return w,low

prime=1009;cx=flint.nmod_mpoly_ctx.get(('z','t'),prime,'lex')
def cv(f):return cx.from_dict({(m[0],m[2]):int(v)%prime for m,v in f.to_dict().items() if int(v)%prime})
G=Z**384*(Z-1)**12*(Z-4)**20*hquad**12
q=tf('squart');uu=[]
for i,f in enumerate(prim):
   low=[bound(f,q,h)[1] for h in (Z,Z-1,Z-4,hquad)]
   assert low==[[384,12,20,12],[392,12,20,12]][i]
   u=cv(f).resultant(cv(q),'t'); degree=u.degrees()[0];dic=u.to_dict()
   assert degree==f.degrees()[0]*16+f.degrees()[2]*12==[1796,1888][i]
   uu.append(flint.nmod_poly([int(dic.get((j,0),0)) for j in range(degree+1)],prime))
g=uu[0].gcd(uu[1]);g0=flint.nmod_poly([int(b)%prime for b in G],prime)
assert g.degree()==g0.degree()==440 and g==g0/g0.leading_coefficient()
print('quartic: degrees 1796/1888 attained at 1009, gcd degree 440; exact Newton bounds (384,12,20,12),(392,12,20,12) pay every common factor')
class BadSplit(Exception):pass
class PR:
 def __init__(self,zero,one,inv,mul,add=lambda a,b:a+b,neg=lambda a:-a):
    self.Z,self.O,self.inv,self.mul,self.add,self.neg=zero,one,inv,mul,add,neg
 def tr(self,a):
    while a and a[-1]==self.Z:a.pop()
    return a
 def plus(self,a,b):
    c=[self.Z]*max(len(a),len(b))
    for i,v in enumerate(a):c[i]=v
    for i,v in enumerate(b):c[i]=self.add(c[i],v)
    return self.tr(c)
 def minus(self,a):return [self.neg(x) for x in a]
 def scale(self,a,v):return self.tr([self.mul(x,v) for x in a])
 def times(self,a,b):
    if not a or not b:return []
    c=[self.Z]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
     if v!=self.Z:
      for j,w in enumerate(b):
       if w!=self.Z:c[i+j]=self.add(c[i+j],self.mul(v,w))
    return self.tr(c)
 def quo(self,a,b):
    a=self.tr(a[:]);b=self.tr(b[:]);assert b
    if len(a)<len(b):return [],a
    q=[self.Z]*(len(a)-len(b)+1);vi=self.inv(b[-1])
    while len(a)>=len(b):
       sh=len(a)-len(b);c=self.mul(a[-1],vi);q[sh]=c
       for j,x in enumerate(b):
          if x!=self.Z:a[sh+j]=self.add(a[sh+j],self.neg(self.mul(c,x)))
       self.tr(a)
    return self.tr(q),a
 def rem(self,a,b):return self.quo(a,b)[1]
 def mon(self,a):return self.scale(a,self.inv(a[-1])) if a else []
 def gcd(self,a,b):
    while b:a,b=b,self.rem(a,b)
    return self.mon(a)
 def xgcd(self,a,b):
    sa,sb=[self.O],[]
    while b:
       q,r=self.quo(a,b);a,b=b,r;sa,sb=sb,self.plus(sa,self.minus(self.times(q,sb)))
    iv=self.inv(a[-1]);return self.scale(a,iv),self.scale(sa,iv)
 def saturate(self,a,b):
    if not b:return [self.O]
    while 1:
       g=self.gcd(a,b)
       if len(g)<=1:return self.mon(a)
       a,rem=self.quo(a,g);assert not rem
 def invmod(self,a,h):
    g,iv=self.xgcd(a,h)
    if len(g)>1:
       if len(g)==len(h):raise ArithmeticError('zero inverse')
       raise BadSplit(g)
    return self.rem(iv,h)
def doit(h0,tag,verbose=True):
 h=Q(h0); qv=Q([0,1]);z0=qv%h;tz=Q([]);to=Q([1])
 def iv(a):
    g,b,_=(a%h).xgcd(h);assert g.degree()==0
    return b/g[0]%h
 K=PR(tz,to,iv,lambda a,b:a*b%h)
 def raw(a):
    dic=a.to_dict();rr=[[] for _ in range(max(m[1] for m in dic)+1)];g={}
    for m,coef in dic.items():
       assert m[3]==0;grp=g.setdefault((m[1],m[2]),{});grp[m[0]]=int(coef)
    for (i,j),d in g.items():
       while len(rr[i])<=j:rr[i].append(tz)
       rr[i][j]=Q([d.get(l,0) for l in range(max(d)+1)])%h
    return [K.tr(t) for t in rr]
 q=K.tr(raw(tf(tag))[0]);assert q,('identically zero q',h,tag)
 dp=K.tr([a*(i+1) for i,a in enumerate(q[1:])]);g=K.gcd(q,dp);q,rem=K.quo(q,g);assert not rem
 q=K.saturate(q,[tz,to]);q=K.mon(q)
 todo=[q];ret=Counter()
 P=3*z*z-15*z+20;q2=ctx.from_dict({(m[0],m[1],0,0):int(v) for m,v in data['A2'].to_dict().items() if m[3]==2})
 D=P*(3+z+r)-5*(z*z-7*z+12)-5*r*(z-2)**2
 Qr=(-18*z**3+66*z**2-60*z)+(9*z**3-21*z**2-8*z+20)*r-2*(3*z**2-9*z+4)*r*r
 A=data['A2'];a=[coeff(A,i) for i in range(3)]; guardlist=[r,r-1,r-2,r-z,D,Qr,q2,a[1]*a[1]-4*a[0]*a[2]]
 rr={n:raw(j) for n,j in rows.items()};guards=[raw(j) for j in guardlist]
 while todo:
    d=todo.pop()
    if len(d)<=1:continue
    try:
       B=PR([], [to], lambda v:K.invmod(v,d),lambda v,w: K.rem(K.times(v,w),d),K.plus,K.minus)
       def red(t):return B.tr([K.rem(c,d) for c in t])
       res=B.gcd(red(rr['fr']),red(rr['s0']));res=B.gcd(res,red(rr['s1']))
       bef=len(res)-1
       for gu in guards:res=B.saturate(res,red(gu))
       after=len(res)-1
       ret[(bef,after)]+=len(d)-1
       if after and verbose:print(' SURVIVE',h,tag,'deg(t,r)',len(d)-1,after, repr(res)[:300],flush=True)
    except BadSplit as e:
       q,r0=K.quo(d,e.args[0]);assert not r0;todo.extend([e.args[0],q])
 return ret

for tag,ds in zip(share,[[5,5,4,5],[4,4,3,3],[16,16,12,12]]):
 for i,(h,d) in enumerate(zip([[-3,1],[-5,3],[-4,1],[-4,-6,3]],ds)):
    result=doit(h,tag,False);assert result==Counter({(1 if i<2 else 0,0):d}),(tag,h,result)
print('all 12 full characteristic-zero small fibres: 5/5/4/5, 4/4/3/3, 16/16/12/12 scale dimensions; no allowed r survives')
