#!/usr/bin/env python3
from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
from fractions import Fraction
from math import factorial,lcm
from functools import reduce
import flint,contextlib,io
p=65537;F=lambda a:flint.nmod_poly(a,p);zt=F([0,1]);zero=F([]);one=F([1])
spec=spec_from_file_location('shape',Path(__file__).resolve().parent.parent/'erk12-late-surplus-two-three-scale-free-charge-shape'/'check.py');s=module_from_spec(spec)
with contextlib.redirect_stdout(io.StringIO()):spec.loader.exec_module(s)
raw=s.mo.original_polynomials();Uraw=[{(i,j,0,k):int(v) for (i,j,k),v in a.terms()} for a in s.aa]
def project_inputs():
 cx=flint.nmod_mpoly_ctx.get(('z','r','t','x'),p,'lex');d={k:cx.from_dict({i:int(c)%p for i,c in v.items()}) for k,v in raw.items()};z,r,t,x=cx.gens();P=3*z*z-15*z+20;da=P*(3+z+r)-5*(z*z-7*z+12);db=5*(z-2)**2;a=-18*z**3+66*z*z-60*z;b=9*z**3-21*z*z-8*z+20;c=-2*(3*z*z-9*z+4);g=a*db**2+b*da*db+c*da**2
 assert d['A'].resultant(d['Zq'],'x')==d['R3'];assert d['fr'].resultant(d['R3'],'t')==62523*z**25*(z-2)**10*r**5*g**5*d['M']
 # There is no full vertical component M(z,.)=0, even at a non-prime-field z.
 gp={}
 for (i,j,k,l),w in raw['M'].items():gp.setdefault(j,{})[i]=int(w)%p
 c=[F([a.get(i,0) for i in range(max(a)+1)]) for a in gp.values()];assert reduce(lambda f,g:f.gcd(g),c).degree()==0
 print('full finite-characteristic inlet resultants verified; no vertical clock factor')
def loader(mp):
 bins={};onez=[]
 for (a,b,t,x),n in mp.items():bins.setdefault((t,x),{}).setdefault(b,{})[a]=int(n)%p
 for tx,rs in sorted(bins.items()):
  rd=max(rs);rr=[zero]*(1+rd)
  for k,vals in rs.items():rr[k]=F([vals.get(j,0) for j in range(max(vals)+1)])
  onez.append((tx,rr))
 return onez
pol={k:loader(v) for k,v in raw.items()};us=[loader(v) for v in Uraw];m0=[[Fraction(factorial(i)*factorial(j),factorial(i+j+1)*w) for i in range(2,7)] for j,w in zip(range(2,6),[1,3,8,20])];LM=lcm(*(v.denominator for rr in m0 for v in rr));mm=[[int(LM*v)%p for v in rr] for rr in m0]
class nonregular(Exception):pass
def specR(rows,z):return [(k,F([int(c(z)) for c in v])) for k,v in rows]
def trim(a):
 while a and not a[-1]:a.pop()
 return a

def calc(z):
 M=specR(pol['M'],z)[0][1]
 if M.degree()!=85 or M.gcd(M.derivative()).degree()>0:raise nonregular('r degree or separability')
 lc=int(M.leading_coefficient());M=M*pow(lc,-1,p)
 def ix(u):
  gg,v,_=u.xgcd(M)
  if gg.degree()!=0:raise nonregular('singular denominator')
  return v*pow(int(gg[0]),-1,p)%M
 def mon(u):
  if not u:return []
  v=ix(u[-1]);return [(a*v)%M for a in u[:-1]]+[one]
 def rem(a,b):
  a=a.copy()
  while a and len(a)>=len(b):
   j=len(a)-len(b);q=a[-1]
   for k,w in enumerate(b[:-1]):a[j+k]-=(w*q)%M
   a.pop();trim(a)
  return a
 def gcd(a,b):
  a=trim(a);b=trim(b)
  while b:
   b=mon(b);a,b=b,rem(a,b)
  return mon(a)
 def as_T(k):
  d=specR(pol[k],z);v=[zero]*(1+max(j for (j,i),w in d));
  for (j,x),w in d:assert not x;v[j]=w
  return v
 fr,R3=as_T('fr'),as_T('R3');assert len(fr)==6 and len(R3)==11;ix(fr[-1]);ix(R3[-1]);g=gcd(fr,R3)
 if len(g)!=2:raise nonregular('t gcd')
 t=-g[0]
 ts=[one]
 for j in range(5):ts.append(ts[-1]*t%M)
 def as_x(k):
  d=specR(pol[k],z);v=[zero]*(1+max(i for (j,i),w in d))
  for (j,i),w in d:v[i]+=w*ts[j]%M
  return v
 ax=as_x('A');xx=as_x('Zq');ix(ax[-1]);ix(xx[-1]);gx=gcd(ax,xx)
 if len(gx)!=2:raise nonregular('x gcd')
 x=-gx[0];xp=[one,x,x*x%M]
 def usv(g):return sum((w*xp[i]%M for (j,i),w in specR(g,z)),zero)
 vs=[usv(g)*ts[4-i]%M for i,g in enumerate(us)];h=[sum((k*w for k,w in zip(row,vs)),zero) for row in mm];q0=(h[0]*h[2]-h[1]*h[1])%M;q1=(h[0]*h[3]-h[1]*h[2])%M;q2=(h[1]*h[3]-h[2]*h[2])%M
 it=ix(t);ga=(-q0+8*q1-88*q2)*it**2%M;gb=(-3*q0+19*q1-154*q2)*it%M
 res=[]
 for g in (ga,gb):
  n=M.degree();w=M.derivative();qs=[];coef=[1]
  for k in range(1,n+1):
   w=w*g%M;qs.append(int(w[n-1]));coef.append((-sum(a*b for a,b in zip(qs,reversed(coef)))*pow(k,-1,p))%p)
  # Ordinary Newton identities, including multiplicity. Check constant term against the independent resultant.
  assert coef[-1]==(-int(M.resultant(g)))%p
  res.extend(coef[1:])
 return res
class Prod:
 def __init__(self,ls):
  self.l=list(range(len(ls)));self.v=[[zt-x for x in ls]]
  while len(self.v[-1])>1:
   h=self.v[-1];self.v.append([h[i]*h[i+1] if i+1<len(h) else h[i] for i in range(0,len(h),2)])
  self.top=self.v[-1][0];self.iv=[pow(int(u),-1,p) for u in self.evaluate(self.top.derivative())]
 def evaluate(self,v):
  aa=[v]
  for h in self.v[-2::-1]:aa=[aa[i//2]%d for i,d in enumerate(h)]
  return [int(v[0]) if v else 0 for v in aa]
 def interpolate(self,ys):
  h0=[flint.nmod_poly([(a*b)%p],p) for a,b in zip(self.iv,ys)]
  for hs in self.v[:-1]:
   h0=[h0[i]*hs[i+1]+h0[i+1]*hs[i] if i+1<len(hs) else h0[i] for i in range(0,len(hs),2)]
  return h0[0]
def reconstruct(c,P,n):
 r,b=P,c;u,v=zero,one
 while b.degree()>n:
  q,rr=divmod(r,b);r,b=b,rr;u,v=v,u-q*v
 if not b or v.degree()>n:return None,None
 h=b.gcd(v);b,v=b//h,v//h;l=pow(int(v.leading_coefficient()),-1,p);return b*l,v*l
def ready(mp):
 bins={}
 for (i,j,k,l),v in mp.items():bins.setdefault((k,l),{}).setdefault(j,{})[i]=int(v)%p
 return [(tup,[F([v.get(i,0) for i in range(max(v)+1)]) if v else F([]) for v in (d.get(j,{}) for j in range(max(d)+1))]) for tup,d in bins.items()]
D={k:ready(v) for k,v in {**raw,**{'U'+str(j):v for j,v in enumerate(Uraw)}}.items()};mom=[[Fraction(factorial(i)*factorial(j),factorial(i+j+1)*w) for i in range(2,7)] for j,w in zip(range(2,6),[1,3,8,20])];L=lcm(*(u.denominator for r in mom for u in r));mom=[[int(L*u)%p for u in r] for r in mom]
class Split(Exception):pass

def test(h,verbose=False):
 K=flint.fq_default_ctx(modulus=flint.fmpz_mod_poly_ctx(p)(list(map(int,h))),fq_type='FQ_NMOD');RP=flint.fq_default_poly_ctx(K);z=K.gen();assert sum((K(int(c))*z**i for i,c in enumerate(h)),K.zero())==0;zero=RP([]);one=RP([K.one()]);r=RP([K.zero(),K.one()]);cz=RP([z]);P=3*z**2-15*z+20
 if z in [K(0),K(1),K(2)] or not P:return ('z guard',0,[])
 def sp(d):return {u:RP([K(list(map(int,a%h))) for a in rs]) for u,rs in d}
 data={k:sp(v) for k,v in D.items()};M=data['M'][(0,0)];assert M;rr=M//M.gcd(M.derivative());g2_0=(-18*z**3+66*z*z-60*z);g2_1=9*z**3-21*z*z-8*z+20;g2_2=-2*(3*z*z-9*z+4);dz=5*(z-2)**2;d0=RP([P*(3+z)-5*(z*z-7*z+12),P]);Qr=RP([g2_0,g2_1,g2_2]);G2=d0**2*g2_2+d0*(g2_1*dz)+RP([g2_0*dz**2]);
 # Full actual chart can be reduced only when original nonzero guards survive.
 for no in [r,r-1,r-2,r-cz,d0-r*dz,Qr,G2]:rr=rr//rr.gcd(no)
 count=rr.degree();pending=[rr];stats=[];survive=[]
 def trim(a):
  while a and not a[-1]:a.pop()
  return a
 while pending:
  m=pending.pop()
  if m.degree()<=0:continue
  try:
   def inv(w):
    a,x,b=w.xgcd(m)
    if a.degree()>0:
     if a.degree()==m.degree():raise ArithmeticError('zero divisor is whole modulus')
     raise Split(a)
    return x/a[0]%m
   def mon(aa):
    if not aa:return []
    q=inv(aa[-1]);return [u*q%m for u in aa[:-1]]+[one]
   def gcd(a,b):
    a=trim(a);b=trim(b)
    while b:
     b=mon(b);w=a[:]
     while len(w)>=len(b):
      v=w[-1];j=len(w)-len(b)
      for i,x in enumerate(b[:-1]):w[j+i]-=v*x%m
      w.pop();trim(w)
     a,b=b,w
    return mon(a)
   def as_t(k):
    d=data[k];return [d.get((i,0),zero)%m for i in range(1+max(i for i,j in d))]
   ft=as_t('fr');assert any(ft);ts=gcd(ft,as_t('R3'));assert ts
   while ts and not ts[0]:ts.pop(0)
   if len(ts)<=1:stats.append(('T0',m.degree()));continue
   if len(ts)!=2:
    if m.degree()!=1:survive.append(('Tnonlinear',m.degree(),len(ts)-1));continue
    at=lambda a:(a%m)[0];rv=-m[0]/m[1];av0=data['A'];ax=RP([at(av0.get((0,k),zero)) for k in range(3)]);ax=ax//ax.gcd(ax.derivative());XP=r
    for no in [XP,XP-1,XP-2,XP-cz,XP-RP([rv]),RP([at(d0)])-XP*dz]:ax=ax//ax.gcd(no)
    ts0=RP([at(a) for a in ts]);parts=[]
    for fx,e in ax.factor()[1]:
     # Work over K[x]/fx, without choosing a root or flattening the field tower.
     dm=data['Zq'];ztt=[sum((RP([at(a)])*XP**j%fx for (k,j),a in dm.items() if k==l),zero) for l in range(1+max(k for k,j in dm))];rad=[RP([v]) for v in ts0];qs=[]
     for i in range(5):qs.append(sum((RP([at(a)])*XP**j%fx for (l,j),a in data['U'+str(i)].items()),zero))
     ht=[[RP([K(row[i])])*qs[i]%fx for i in range(4,-1,-1)] for row in mom]
     def plus(a,b,sg=1):return trim([((a[i] if i<len(a) else zero)+(b[i] if i<len(b) else zero)*sg)%fx for i in range(max(len(a),len(b)))])
     def times(a,b):
      v=[zero for j in range(len(a)+len(b)-1)]
      for j,aa in enumerate(a):
       for k,bb in enumerate(b):v[j+k]+=aa*bb%fx
      return trim(v)
     old=m;m=fx
     try:
      tt=gcd(rad,ztt)
      for a,b,c,d in [(0,2,1,1),(0,3,1,2),(1,3,2,2)]:tt=gcd(tt,plus(times(ht[a],ht[b]),times(ht[c],ht[d]),-1))
     finally:m=old
     parts.append((fx.degree(),len(tt)-1));
     if len(tt)>1:survive.append(('Tnonlinear final',fx.degree(),len(tt)-1))
    stats.append(('degree-five scale',len(ts)-1,ax.degree(),parts));continue
   t=-ts[0];tv=[one]
   for i in range(5):tv.append(tv[-1]*t%m)
   def as_x(k):
    d=data[k];ss=[zero]*(1+max(j for i,j in d))
    for (i,j),w in d.items():ss[j]+=w*tv[i]%m
    return ss
   ax=as_x('A');assert any(ax);gx=gcd(ax,as_x('Zq'));assert gx
   if len(gx)<=1:stats.append(('Xno',m.degree()));continue
   if len(gx)!=2:survive.append(('Xnonlinear',m.degree(),len(gx)-1));continue
   x=-gx[0]
   f=m
   for w in (x,x-1,x-2,x-cz,x-r,d0-x*dz):f=f//f.gcd(w)
   x2=x*x%m;xx=[one,x,x2];vs=[sum((b*xx[j]%m for j,b in enumerate(as_x('U'+str(i)))),zero) for i in range(5)]
   # No assumption that either endpoint coefficient reduces to a unit.
   hu=[sum((wi*bi*tv[4-i]%m for i,(wi,bi) in enumerate(zip(mr,vs))),zero) for mr in mom];g=[(hu[0]*hu[2]-hu[1]**2)%m,(hu[0]*hu[3]-hu[1]*hu[2])%m,(hu[1]*hu[3]-hu[2]**2)%m]
   f=f.gcd(g[0]).gcd(g[1]).gcd(g[2]);stats.append(('three minors',m.degree(),f.degree()));
   if f.degree()>0:survive.append(('true',f.degree()))
  except Split as err:
   b=err.args[0];pending.extend([b,m//b])
 return ('done',count,(stats,survive))
def certified_images():
 pts=[];rows=[]
 for z0 in range(7,13007):
  try:row=calc(z0)
  except nonregular:continue
  pts.append(z0);rows.append(row)
 assert len(pts)>12000
 # Propose common denominators from three shifts. They are not assumed correct:
 # every single characteristic coefficient is verified below, on more fibres than its degree bound.
 A=Prod(pts[:7500]);polys=[];images=[]
 for ix in (0,1):
  cand=[]
  for v in [0,1,2]:
   ys=[]
   for row in rows[:7500]:
    w=1
    for co in row[ix*85:(ix+1)*85]:w=(w*v+co)%p
    ys.append(w)
   n,d=reconstruct(A.interpolate(ys),A.top,(7500-1)//2);assert n is not None;cand.append(d)
  Den=reduce(lambda a,b:a*b//a.gcd(b),cand,one);assert Den.degree()==[1776,1806][ix]
  aa=Prod(pts[:3500]);bb=Prod(pts[3500:]);vals=aa.evaluate(Den)+bb.evaluate(Den);P=[]
  for j in range(85):
   yy=[u*row[ix*85+j]%p for u,row in zip(vals,rows)];w=aa.interpolate(yy[:3500]);assert bb.evaluate(w)==yy[3500:];P.append(w)
  degree=max(Den.degree(),max(w.degree() for w in P));assert degree==[3406,3429][ix] and degree+7528<len(pts)
  assert reduce(lambda a,b:a.gcd(b),P,Den).degree()==0
  polys.append(P[-1]);images.append(degree)
 print('all 85 coefficients of both projective image polynomials certified on',len(pts),'regular fibres; z degrees',images,'common denominators 1776 and 1806')
 g=polys[0].gcd(polys[1]);assert g.degree()==1890;fs=g.factor()[1];assert len(fs)==20 and sum(h.degree() for h,e in fs)==251
 assert sorted((h.degree(),e) for h,e in g.factor_squarefree()[1])==sorted([(1,80),(1,288),(1,290),(2,60),(3,24),(3,30),(3,140),(7,10),(230,2)])
 print('zero-section intersection degree 1890; precisely 251 distinct geometric residues, 20 finite fields including degree 218')
 n5=0
 for h,e in fs:
  mode,count,st=test(h)
  if mode=='z guard':continue
  stats,survive=st;assert not survive
  for row in stats:
   if row[0]=='degree-five scale':assert row[1:]==(5,1,[(1,0)]);n5+=h.degree()
   if row[0]=='three minors':assert row[-1]==0
 assert n5==7;print('all original guarded fibres empty, including the three anomalous quintic-scale fields covering seven z residues; no endpoint-unit assumption')
if __name__=='__main__':project_inputs();certified_images()
