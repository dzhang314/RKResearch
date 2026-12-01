from pathlib import Path
from itertools import combinations
from importlib.machinery import SourceFileLoader
from fractions import Fraction
import json,sys,hashlib
from flint import fmpq_poly as Q,fmpz_poly as Z
R=Path(__file__).resolve().parent;B=R.parent/'sdirk-eight-ten-stage-depth-seven-finite-real-diagonals'
wm=SourceFileLoader('q',str(B/'word_matrix.py')).load_module();G=Z(json.loads((B/'candidates.json').read_text())['factors']['d9']);assert G.degree()==9 and G.factor()[1]==[(G,1)]
p=Q(G);zero=Q([]);one=Q([1]);sols=[]
def inv(a):
 d,u,_=a.xgcd(p);assert d==1 and (a*u)%p==one;return u
def clean(f):return {m:v%p for m,v in f.items() if not (v%p).is_zero()}
def sub(f,j,x):
 z={};j1=1<<j
 for u,a in f.items():
  if u&j1:u^=j1;a=(a*x)%p
  z[u]=z.get(u,zero)+a
 return clean(z)
def vars(f):return [u for u in range(6) if any(m&(1<<u) for m in f)]
def render(x):return [str(u) for u in x]
def solve(fs,free,assign=None):
 if assign is None:assign={}
 fs=[(s,f) for s,f in fs if f]
 for src,f in fs:
  if not vars(f):assert not f[0].is_zero();return ('reject',src,render(f[0]))
 if not fs:sols.append((free,assign));return ('pass',tuple(free))
 def split(j,x):return solve([(src,sub(f,j,x)) for src,f in fs],free-{j},{**assign,j:x})
 for src,f in fs:
  v=vars(f)
  if len(v)==1:
   j=v[0];c,a=f.get(0,zero),f[1<<j];x=(-c*inv(a))%p;return ('linear',src,j,render(x),split(j,x))
 for src,f in fs:
  v=vars(f)
  if len(v)!=2:continue
  i,j=v;A=f.get(0,zero);B=f.get(1<<i,zero);C=f.get(1<<j,zero);D=f.get((1<<i)|(1<<j),zero)
  if not D.is_zero() and ((A*D-B*C)%p).is_zero():
   x=(-C*inv(D))%p;y=(-B*inv(D))%p
   assert ((D*x*y-A)%p).is_zero();return ('split',src,i,j,render(x),render(y),split(i,x),split(j,y))
 raise RuntimeError(('unfinished',free))
def run(S,M):
 fs=[];n=len(M);sols.clear()
 for k in S:
  left=[i for i,q in enumerate(M) if q<k];right=[i for i,q in enumerate(M) if k<q]
  for la in range(1,len(left)+1):
   for L in combinations(left,la):
    for ta in range(1,len(right)+1):
     for T in combinations(right,ta):
      f=clean({m:Q(t) for m,t in wm.covariance(M,L,T).items()});
      if f and all(f!=o for _,o in fs):fs.append(((k,L,T),f))
 tr=solve(fs,set(range(n)));cert=lambda t: ((t[0],t[1]) if t[0]=='reject' else t if t[0]=='pass' else (t[0],t[1],t[2],cert(t[-1])) if t[0]=='linear' else (t[0],t[1],t[2],t[3],cert(t[-2]),cert(t[-1])))
 rec=cert(tr);hits=[]
 for free,x in sols:
  assert not free
  k=[render(x[j]) for j in range(n)];assert k not in hits;hits.append(k)
  for _,f in fs:
   z=f
   for j in range(n):z=sub(z,j,x[j])
   assert not z
 return {'numberEquations':len(fs),'tree':rec,'survivingClockTuples':hits}
def allcases():
 from itertools import chain
 D=json.loads((B/'candidates.json').read_text());out={};summary={}
 for S in chain(combinations(range(1,7),5),combinations(range(1,7),4)):
  for M in [S]+([tuple(sorted((*S,q))) for q in range(1,7) if q not in S] if len(S)==4 else []):
   eligible=[u for u in combinations(M,4) if any(u[0]<k<u[2] for k in S) and any(u[1]<k<u[3] for k in S)]
   active=set.intersection(*(set(D['rawResultantFactorization'][''.join(map(str,u))]) for u in eligible))-{'g','L'}
   if len(M)==5:assert active=={'d9'}
   k=''.join(map(str,S))+':'+''.join(map(str,M));res=run(S,M);res['eligibleQuartets']=[''.join(map(str,u)) for u in eligible];out[k]=res
   want=3 if len(M)==4 else 0;assert len(res['survivingClockTuples'])==want;txt=json.dumps(res['tree']);print(k,'cuts',len(eligible),'original-degree-9 equations',res['numberEquations'],'linear',txt.count('"linear"'),'splits',txt.count('"split"'),'inconsistent',txt.count('"reject"'),'finite survivors',want,flush=True)
 return out
if __name__=='__main__':
 import os
 c=allcases();target=R/'rank-traces.json';raw=json.dumps(c,separators=(',',':'),sort_keys=True)+'\n'
 if os.environ.get('RK8_EMIT')=='1':target.write_text(raw)
 else:assert target.read_text()==raw
 print('six five-singleton and 30 true-singleton/extra-mark placements impossible; three finite d9 clock tuples for each four-singleton residual')
