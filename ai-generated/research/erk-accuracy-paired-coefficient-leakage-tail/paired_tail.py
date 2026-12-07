#!/usr/bin/env python3
"""Correlated scaled coefficient-conversion series certificates on archived IVPs."""
from pathlib import Path
import argparse,collections,gzip,hashlib,importlib.util,json,math,statistics,sys,time
import gmpy2 as G
from gmpy2 import mpq as Q
from flint import arb,arb_poly,ctx

BASE='erk-accuracy-memory-electrodiffusion-holdout/'
PIN={
'erk-accuracy-signed-local-tail-certificate/signed_tail.py':'1c3e08ea0e8481d3481f4e56f741b305d34160af3d5c9b3a0648bdd1e097a74f',
BASE+'catalog.json':'873722c90afa4b1dad4a6dddb56bfae1f6c003485ec3414aa432b2a687729f18',
BASE+'format-tables.json.gz':'c2c0cb91e36f9a814f4cb00d159966ac7cb3cbf3092cde9622554b3ca48903df',
BASE+'methods.json':'55438505fd3d2472cead9a3beff56344318d48ca6911ac49f15a7a132efd9829',
BASE+'local-observations.json.gz':'d8175cc6ddcbfdf681670d021557f3fc0c03cf1b21cdd0922fd95a4191c8f581',
BASE+'program.py':'bd10dc72098574b4e2faed47d4ed64f6f44f424b1e0421036f63972c425a62d6',
BASE+'tableau-inputs.json':'177f675f41329c32772578cf241e94c339fbaf4e6e52a431c2faa8513f31b0cf',
}
DEPTHS=(2,4,6,9,12)
BITS=(11,24,53,113)
DIVS=(1,2,4)
IDS=('gle-exponential-memory','periodic-ionic-electrodiffusion','nonlocal-aggregation-gradient')
def module(name,path):
 s=importlib.util.spec_from_file_location(name,path);x=importlib.util.module_from_spec(s);s.loader.exec_module(x);return x
def read(path):
 return json.load(gzip.open(path,'rt')if path.suffix=='.gz'else path.open())
def configure(repo):
 global S,MP,FMT,MS,MODELS,OBS,cv,up,hi,lo,absup,summ,mass,nrm2
 R=Path(repo).resolve();ctx.prec=448
 for k,v in PIN.items():assert hashlib.sha256((R/k).read_bytes()).hexdigest()==v,k
 S=module('old_signed_tail',R/'erk-accuracy-signed-local-tail-certificate/signed_tail.py')
 MP=module('locked_polynomial_program',R/BASE/'program.py')
 cv,up,hi,lo,absup,summ,mass,nrm2=S.cv,S.up,S.hi,S.lo,S.absup,S.summ,S.mass,S.nrm2
 FMT={z['id']:z for z in read(R/BASE/'format-tables.json.gz')}
 MS={z['id']:z for z in read(R/BASE/'methods.json')if z['id']!='HeHuangQD4'}
 assert len(MS)==51 and len(FMT)==52 and FMT['HeHuangQD4']['intervals']==FMT['Classical RK4']['intervals']
 MODELS=[z for z in read(R/BASE/'catalog.json')if z['id']in IDS];assert len(MODELS)==3
 OBS={z['id']:{(r['method'],r['state'],r['div']):r for r in z['observations']}for z in read(R/BASE/'local-observations.json.gz')if z['id']in IDS}
def bc(x):return cv(x)if isinstance(x,str)else cv(x[0]).union(cv(x[1]))
def tableau(z):
 A,b=z;A=tuple(tuple(bc(x)for x in row)for row in A);b=tuple(map(bc,b))
 assert len(A)==len(b) and all(len(row)==i for i,row in enumerate(A))
 return A,b
class Pair:
 __slots__=('x','v','u')
 def __init__(self,x,v,u):self.x=x;self.v=v;self.u=u
 def __add__(self,o):return Pair(self.x+o.x,self.v+o.v,self.u)
 def __mul__(self,o):
  # Exact arithmetic at theta=0,u; all dependency loss is outward.
  return Pair(self.x*o.x,self.x*o.v+self.v*o.x+self.u*self.v*o.v,self.u)
 def zero(self):return len(self.x)==0 and len(self.v)==0
 def truncate(self,n):return Pair(self.x.truncate(n),self.v.truncate(n),self.u)
 def shift(self,H,n=None):
  z=Pair(H*self.x.left_shift(1),H*self.v.left_shift(1),self.u)
  return z if n is None else z.truncate(n)
class Field:
 def __init__(self,m,y):
  self.m=m;self.y=tuple(y);self.n=self.d=m['dimension'];self.H=Q(m['h'])
  F,L,der,clock=S.derivative_profile(m,y);assert not clock
  self.g=[cv(x)/math.factorial(k)for k,x in enumerate(der)]
  self.prog=MP.Program(m);self.fball=self.prog.evaluator(cv)
 def eval(self,X):
  return self.fball(arb(0),tuple(cv(a)+b for a,b in zip(self.y,X)))
 def gp(self,S):return up(self.g[1]+2*self.g[2]*S+3*self.g[3]*S*S)
 def gpp(self,S):return up(2*self.g[2]+6*self.g[3]*S)
 def pair_evaluator(self,u):
  def const(v):return Pair(arb_poly([cv(v)]),arb_poly([]),u)
  y=tuple(map(const,self.y));F=self.prog.evaluator(const);zero=const(0)
  return lambda P:F(zero,tuple(a+b for a,b in zip(y,P)))
def coeff_pairs(A,b,Ah,bh,u):
 def p(a,ah):return Pair(arb_poly([a]),arb_poly([(ah-a)/u]),u)
 return tuple(tuple(p(a,c)for a,c in zip(x,y))for x,y in zip(A,Ah)),tuple(p(a,c)for a,c in zip(b,bh))
def comb(row,K,d,u):
 zero=Pair(arb_poly([]),arb_poly([]),u)
 return tuple(sum((a*v[k]for a,v in zip(row,K)if not a.zero()),zero)for k in range(d))
def stages(F,A,N,u,phi):
 P=[];K=[];H=cv(F.H)
 for row in A:
  X=tuple(q.shift(H,N+1)for q in comb(row,K,F.d,u))
  P.append(X);K.append(tuple(q.truncate(N)for q in phi(X)))
 return P
def components(P,u):
 a=tuple(z.x for z in P);d=tuple(z.v for z in P)
 return a,d,tuple(x+u*v for x,v in zip(a,d))
def enrich(F,A,b,P,N,u,phi):
 P=[tuple(z.truncate(N+1)for z in row)for row in P]
 K=[phi(row)for row in P]
 V=tuple(z.shift(cv(F.H)).v for z in comb(b,K,F.d,u))
 # All output terms are combined signed, retaining the entire finite composition.
 P=[components(x,u)for x in P];K=[components(x,u)for x in K]
 # Cache exactly the same outward coefficient norms formerly recomputed
 # at each radius. Preserve the original summation and multiplication order.
 def profiles(Z):
  return [[tuple(S.norm1(p[k]for p in v)for k in range(max(map(len,v),default=0)))for v in row]for row in Z]
 return P,K,V,profiles(P),profiles(K)
def profmass(v,r,first=0):
 w=cv(r)
 return up(summ(v[k]*w**k/1 for k in range(first,len(v))))
def tails(F,A,b,Ah,bh,data,N,r,u):
 P,K,L,MP0,MK0=data;hr=cv(F.H*r)
 e=[];d=[];eh=[];base=[];delta=[];store=[]
 for i,(row,rowh)in enumerate(zip(A,Ah)):
  ei=up(hr*summ(absup(a)*v for a,v in zip(row,e)))
  di=up(hr*summ(absup(a)*v+absup((a-c)/u)*w for a,c,v,w in zip(rowh,row,d,e)))
  ehi=up(hr*summ(absup(a)*v for a,v in zip(rowh,eh)))
  S0,Sd,Sh=(profmass(X,r)for X in MP0[i])
  t=up(F.gp(up(S0+ei))*ei)
  v=up(F.gp(up(S0+ei+u*(Sd+di)))*di+F.gpp(up(S0+ei+u*Sd))*ei*Sd)
  th=up(F.gp(up(Sh+ehi))*ehi)
  base.append(t);delta.append(v);store.append(th)
  e.append(up(profmass(MK0[i][0],r,N)+t))
  d.append(up(profmass(MK0[i][1],r,N)+v))
  eh.append(up(profmass(MK0[i][2],r,N)+th))
 J=up(hr*summ(absup(a)*v+absup((a-c)/u)*w for a,c,v,w in zip(bh,b,delta,base)))
 # Same enriched signed center; independent absolute stage-tail addition.
 naive=up(hr*(summ(absup(a)*v for a,v in zip(b,base))+summ(absup(a)*v for a,v in zip(bh,store)))/u)
 return J,naive
def bound(F,L,r,tail):
 center=S.at(L,r)
 return S.bound_with_tail(F,center,tail)
def interval_ratio(v):
 return float(v[1]/v[0])if v[0]>0 else None
def compact(v):
 return S.pair(*v)
def output_hash(x):return (json.dumps(x,sort_keys=True,separators=(',',':'),allow_nan=False)+'\n').encode()
def observe(m,selection=None,states=None):
 out=[];counts=collections.Counter();fail=[]
 for state,y in enumerate(m['states']):
  if states is not None and state not in states:continue
  F=Field(m,tuple(map(Q,y)));H=F.H;start=time.monotonic()
  for k,z in MS.items():
   if selection is not None and k not in selection:continue
   A,b=tableau(FMT[k]['intervals'])
   ref={j:S.direct(F,A,b,H/j)for j in DIVS}
   for q in BITS:
    Ah,bh=tableau(FMT[k]['rounded'][str(q)]);u=cv(Q(2)**(-q))
    a,w=coeff_pairs(A,b,Ah,bh,u);phi=F.pair_evaluator(u)
    P=stages(F,a,max(DEPTHS),u,phi)
    ACT={};old={}
    for div in DIVS:
     o=OBS[m['id']].get((k,state,div))
     if o is None or str(q)not in o['formats']:
      fail.append((k,state,div,q,'archive invalid/absent'));continue
     old[div]=o['formats'][str(q)]
     v=tuple((x-y)/u for x,y in zip(S.direct(F,Ah,bh,H/div),ref[div]))
     ACT[div]=nrm2(v);counts['directChecks']+=1
     assert ACT[div][0]>0,(m['id'],k,state,div,q,'unresolved direct scaled leakage')
     actual=float((ACT[div][0]+ACT[div][1])/2)*2.**(-q)
     assert abs(actual/old[div]['coefficient']-1)<1e-11,(m['id'],k,state,div,q,'archive coefficient',actual,old[div]['coefficient'])
    rec={j:[]for j in ACT}
    for N in DEPTHS:
     dat=enrich(F,a,w,P,N,u,phi);L=dat[2]
     k0=z['format'][str(q)]['leadingGrade']
     assert all(p[i].contains(0)for p in L for i in range(k0))
     counts['lowerGradeChecks']+=len(L)*k0
     if N==2:
      for j in ACT:
       v=old[j]['signedLeak3']
       if v is None or v<=0:continue
       c=nrm2(S.at(tuple(p.truncate(4)for p in L),Q(1,j)));p=float((c[0]+c[1])/2)*2.**(-q)
       assert abs(p/v-1)<1e-11,(m['id'],k,state,j,q,'archived signed leakage predictor',p,v)
       counts['signedLeak3Checks']+=1
     J0,B0=tails(F,A,b,Ah,bh,dat,N,Q(1),u)
     for j,v in ACT.items():
      r=Q(1,j);J,B=(J0,B0)if j==1 else tails(F,A,b,Ah,bh,dat,N,r,u)
      R=up(J0*cv(r**(N+2)))
      bounds=[bound(F,L,r,t)for t in (J,R,B)]
      for o in bounds:
       if o[0]<=v[0]<=v[1]<=o[1]:
        counts['fullContainmentChecks']+=1
       else:
        assert o[0]<=v[1]and v[0]<=o[1],(m['id'],k,state,j,q,N,'disjoint verified intervals',list(map(float,o)),list(map(float,v)))
        assert v[1]-v[0]<=v[0]*Q(2)**(-200) and o[1]-o[0]<=v[0]*Q(2)**(-190),(m['id'],k,state,j,q,N,'noncontainment outside independent reference floor',float((v[1]-v[0])/v[0]),float((o[1]-o[0])/v[0]))
        counts['overlapAtReferenceFloor']+=1
       counts['comparisonChecks']+=1
      rat=float(hi(J)/hi(B))if hi(B)>0 else None
      rec[j].append({'N':N,'intervals':[compact(o)for o in bounds],'ratios':[interval_ratio(o)for o in bounds],
                     'pairedScaledTail':float(hi(J)),'independentScaledTail':float(hi(B)),
                     'tailRatio':rat,'reuseScaledTail':float(hi(R))})
    for j in ACT:out.append({'method':k,'order':z['order'],'state':state,'div':j,'q':q,'directScaled':compact(ACT[j]),'depths':rec[j]})
  print(m['id'],'state',state,'records',len(out),'seconds',round(time.monotonic()-start,2),flush=True)
 return {'id':m['id'],'rows':out,'counts':dict(counts),'failures':fail}
def summary(x):
 out={}
 for q in sorted({r['q']for r in x['rows']}):
  rows=[v for v in x['rows']if v['q']==q];z={}
  for N in DEPTHS:
   a=[next(d for d in v['depths']if d['N']==N)for v in rows];s={}
   for i,c in enumerate(('paired','reuse','independent')):
    r=[v['ratios'][i]for v in a];s[c]={'positiveLower':sum(v is not None for v in r),'ratioLE1p01':sum(v is not None and v<=1.01 for v in r)}
   t=[v['tailRatio']for v in a if v['tailRatio']is not None]
   if t:s['pairedToIndependentTail']=[min(t),statistics.median(t),max(t)]
   z[str(N)]=s
  out[str(q)]={'records':len(rows),'depths':z}
 return {'id':x['id'],'records':len(x['rows']),'counts':x['counts'],'failures':x['failures'],'byPrecision':out}
def main():
 P=argparse.ArgumentParser();P.add_argument('--repo',required=True,type=Path);P.add_argument('--models',nargs='+');P.add_argument('--methods',nargs='+');P.add_argument('--states',nargs='+',type=int)
 P.add_argument('--expected',type=Path);P.add_argument('--out',type=Path);a=P.parse_args();configure(a.repo)
 out=[];expected=json.load(a.expected.open())if a.expected else None
 for m in MODELS:
  if a.models and m['id']not in a.models:continue
  x=observe(m,a.methods,a.states);r=output_hash(x);h=hashlib.sha256(r).hexdigest();print('MODEL',m['id'],'SHA256',h,'bytes',len(r),'gzip',len(gzip.compress(r,mtime=0)),flush=True)
  s=summary(x);print('SUMMARY',json.dumps(s,sort_keys=True,separators=(',',':')),flush=True)
  if expected:assert h==expected['models'][m['id']]['sha256']
  if a.out:out.append(x)
 if a.out:
  with gzip.GzipFile(filename=str(a.out),mode='wb',mtime=0)as f:f.write(output_hash(out))
if __name__=='__main__':main()
