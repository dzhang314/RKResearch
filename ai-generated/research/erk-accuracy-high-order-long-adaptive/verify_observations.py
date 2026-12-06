"""Independent rational RNE replay and exact endpoint/cost accounting.

Freeze the replay to the loosest predeclared tolerance, across every model,
method and format. It replays the already accepted mesh and is not a second
controller simulation. Rounding additions/multiplications uses exact rational
integer quotient/tie decisions, not MPFR arithmetic.
"""
import argparse,sys,math,json,importlib.util,hashlib,random
from pathlib import Path
from collections import Counter
import gmpy2 as G
from gmpy2 import mpq as Q
from flint import ctx
import design as d

p=argparse.ArgumentParser();p.add_argument('--repo',required=True,type=Path);a=p.parse_args();R=a.repo.resolve();L=d.L
M,S,D,H=d.inputs(R);M={z['id']:z for z in M}
assert d.read(L/'design.json')==D and d.read(L/'input-hashes.json')==H
for path,h in d.read(L/'table-input-hashes.json').items():assert d.digest(R/path)==h
for x in (R/'erk-accuracy-canonical-conditioning-empirical',R/'erk-accuracy-scalar-minimax-profile',R/'erk-accuracy-external-exact-high-orders'):
 sys.path.insert(0,str(x))
from catalog import catalog
from conditioning import Domain
E=R/'erk-accuracy-embedded-adaptive';sys.path.insert(0,str(E))
sp=importlib.util.spec_from_file_location('actual_bit_replay_program',E/'rkstep.py')
m0=importlib.util.module_from_spec(sp);sp.loader.exec_module(m0);Program=m0.Program
ctx.prec=448;T,_=catalog(R)
def floorlog2(z):
 z=abs(Q(z));assert z>0;n=z.numerator;w=z.denominator;e=n.bit_length()-w.bit_length()
 if e>=0:
  if n<w<<e:e-=1
 else:
  if n<<(-e)<w:e-=1
 return e
def rn(z,q):
 z=Q(z)
 if not z:return Q(0)
 sign=-1 if z<0 else 1;z=abs(z);e=floorlog2(z);k=q-1-e
 a,b=z.numerator,z.denominator
 if k>=0:a<<=k
 else:b<<=-k
 x,r=divmod(a,b);x+=int(2*r>b or(2*r==b and x%2==1))
 return Q(sign*x,2**k)if k>=0 else Q(sign*x*2**(-k))
def monom_gap(v,q):
 a=abs(v);e=floorlog2(a);h=Q(2)**e;g=Q(2)**(e-q+1)
 return g/2 if a==h else g
def matches_mpfr(z,q):
 with G.context(precision=q):return rn(z,q)==Q(G.mpfr(Q(z)))
rng=random.Random(412920);Ncheck=0
for q in map(int,d.TOLS):
 for j in range(500):
  a=rng.randint(-2**(q+3),2**(q+3));b=rng.randint(1,2**(q+2));z=Q(a,b)*Q(2)**rng.randint(-500,500)
  assert matches_mpfr(z,q);Ncheck+=1
 for e in (-100,-1,0,1,100):
  x=Q(2)**e;h=Q(2)**(e-q+1)
  for a in (-1,1):
   for k in (Q(-1,2),Q(-1,4),Q(1,2),Q(3,2)):
    assert matches_mpfr(a*(x+k*h),q);Ncheck+=1
def rounding(z,q):
 A,b=z['table'];U={}
 def r(v,i,j):
  if z['kind']=='rational':return rn(v,q)
  if z['kind']=='algebra':return z['ring'].dyadic_round(v,q)
  a,b=map(lambda x:rn(x,q),v)
  if a==b:return a
  assert (i,j)==(11,10) and a<=0<=b and max(abs(a),abs(b))<Q(1,10**190)
  U[i,j]=max(abs(a),abs(b));return Q(0)
 AA=tuple(tuple(r(v,i,j)for j,v in enumerate(row))for i,row in enumerate(A));bb=tuple(r(v,len(A),j)for j,v in enumerate(b))
 n=1+max(i for i,v in enumerate(bb)if v);return tuple(tuple((j,v)for j,v in enumerate(row)if v)for row in AA[:n]),tuple((j,v)for j,v in enumerate(bb[:n])if v),U
RND={k:{q:rounding(T[k],q)for q in map(int,d.TOLS)}for k in d.METHODS}
def field(P,y,q):
 V=list(y)+[Q(0)]
 for op,*a in P.ops[P.d+1:]:
  if op=='const':V.append(rn(a[0],q));continue
  x=V[a[0]]
  if op=='neg':V.append(-x);continue
  y=V[a[1]]
  V.append(rn({'add':lambda:x+y,'sub':lambda:x-y,'mul':lambda:x*y,'div':lambda:x/y}[op](),q))
 return tuple(V[i]for i in P.outputs)
def step(q,T,P,y,h,C):
 A,b,U=T;n=len(y);K=[]
 def combine(row):
  z=[Q(0)]*n
  for j,v in row:
   for l,g in enumerate(K[j]):z[l]=rn(z[l]+rn(v*g,q),q)
  return z
 for i,row in enumerate(A):
  r=combine(row);z=tuple(rn(u+rn(h*v,q),q)for u,v in zip(y,r))
  if U and i==11:
   assert all(j<10 for j,v in row)
   for l,(v,g)in enumerate(zip(r,K[10])):
    a=rn(U[11,10]*abs(g),q)
    if a:
     if v:assert 2*a<monom_gap(v,q)
     else:
      p=rn(h*a,q);assert not p or 2*p<monom_gap(y[l],q)
    C['tapMargins']+=1
  K.append(field(P,z,q));C['rhsReplays']+=1
 z=tuple(rn(u+rn(h*v,q),q)for u,v in zip(y,combine(b)));C['halfSteps']+=1
 return z
def diff(x,y):return tuple(Q(a)-Q(b)for a,b in zip(x,y))
def squared(x,n):return sum(v*v for v in x[:n])/n
def close_norm(x,n,a):
 b=squared(x,n)
 if not b:return a==0
 # Stored float norms derived by rounded sqrt, permit tiny display tolerance.
 return abs(float(b)/(a*a)-1)<2e-14
C=Counter(roundingTests=Ncheck);refs={z['id']:z for z in d.read(L/'references.json.gz')}
for zz in d.read(L/'observations.json.gz'):
 m=M[zz['id']];P=Program(m);n=m['physicalDimension'];U=refs[zz['id']];truth=tuple(map(Q,U['endpoint']));rad=Q(U['radiusUpper']);h0=Q(m['horizon'])/d.TICKS;now=C.copy()
 for z in zz['rows']:
  C['rows']+=1;k=z['method'];q=z['bits'];s=S[k]['usedStages'];N=len(z['acceptedTicks'])
  assert len(RND[k][q][0])==s
  assert N==z['counters']['accepted'] and N+z['counters']['rejectedEstimate']+z['counters']['rejectedGuard']==z['counters']['attempts']
  assert z['rhsCalls']==z['acceptedRHSCalls']+z['rejectedRHSCalls']<=d.MAX_RHS
  assert (3*s-2)*N<=z['acceptedRHSCalls']<=(3*s-1)*N and 0<=z['guardFailureRHSCalls']<=z['rejectedRHSCalls']
  assert z['completedTicks']==sum(z['acceptedTicks'])<=d.TICKS and all(x>0 for x in z['acceptedTicks'])
  assert z['margin']['checks']==sum(z['margin'][j]for j in ('rowMargins','stateMargins','zeroProducts'))
  if z['status']!='complete':assert z['completedTicks']<d.TICKS;continue
  C['complete']+=1;assert z['completedTicks']==d.TICKS
  F,I,J=map(lambda x:tuple(map(Q,z[x])),('endpointF','endpointI','endpointC'));e=diff(F,truth)
  lo,hi=map(Q,z['endpointTruthRMSBounds']);assert 0<=lo<=hi
  assert (not lo or (lo+rad)**2<=squared(e,n)) and (hi-rad)**2>=squared(e,n) and hi>=rad
  a,b,c=diff(I,truth),diff(J,I),diff(F,J);assert tuple(sum(x)for x in zip(a,b,c))==e
  for name,v in (('truncation',a),('coefficient',b),('arithmetic',c),('total',e)):assert close_norm(v,n,z['errors'][name])
  C['exactEndpointAccounting']+=1
  if z['toleranceExponent']!=min(d.TOLS[str(q)]):continue
  y=tuple(map(Q,m['initialState']));assert all(rn(v,q)==v for v in y)
  for t in z['acceptedTicks']:
   h=h0*t/2;assert rn(h,q)==h
   y=step(q,RND[k][q],P,y,h,C);y=step(q,RND[k][q],P,y,h,C)
  assert y==F,(zz['id'],k,q);C['independentActualEndpointReplays']+=1
 print('RNE replay',zz['id'],dict(C-now),flush=True)
d.dump(L/'independent-validation.json',dict(C))
print('PASS',dict(C),flush=True)
