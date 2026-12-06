"""Exact nearby representatives of the published Hairer/Ono 17-stage charts."""
import sys
from pathlib import Path
HERE=Path(__file__).resolve().parent
for p in (HERE.parent/'feagin-exact-reconstruction',HERE.parent/'erk-accuracy-feagin-exact-reconstruction'):
 if (p/'feagin.py').exists():sys.path.insert(0,str(p));break
from feagin import *
from feagin12 import third
from fractions import Fraction
from importlib import util
def rational_near(v):
 a=Fraction(str(v)).limit_denominator(10**12)
 return Q(a.numerator,a.denominator)
def parse(path,id):
 raw=path.read_text()
 src=raw.split('module procedure '+id+'\n')[1].split('end procedure '+id)[0]
 d={k:Q(v.replace('-.','-0.'))for k,v in re.findall(r'parameter :: ([abc]\d+)\s*=\s*([+.eE\d-]+)_wp',src)}
 c=tuple(d.get('a'+str(i+1),Q(i==16))for i in range(17))
 b=tuple(d.get('c'+str(i+1),Q(0))for i in range(17))
 A=tuple(tuple(d.get('b'+str(i+1)+str(j+1),Q(0))for j in range(i))for i in range(17))
 assert max(abs(sum(row)-x)for row,x in zip(A,c))<Q(1,10**70)
 return dict(c=list(map(str,c)),b=list(map(str,b)),A=[list(map(str,r))for r in A],sourceSha256=sha(path))
def clock_weights(z,swapped):
 c0,b0,A0=tuple(map(Q,z['c'])),tuple(map(Q,z['b'])),tuple(tuple(map(Q,r))for r in z['A'])
 base,x=lobatto(10);f=F(base.r)
 hi=6 if swapped else 5;lo=5 if swapped else 6
 c1q=rational_near(c0[1]);chq=rational_near(c0[hi])
 c1,ch=f.c(c1q),f.c(chq)
 w=f.sub(f.one,x[1]);t=f.sub(f.one,ch)
 clq=rational_near(c0[lo])
 freeClockIndex=hi;freeClock=chq
 if abs(clq-c0[lo])<Q(1,10**65):
  cl=f.c(clq);v=f.sub(f.one,cl)
  t=f.div(f.mul(w,f.sub(f.scale(v,4),f.scale(w,3))),f.sub(f.scale(v,6),f.scale(w,4)))
  ch=f.sub(f.one,t)
  freeClockIndex=lo;freeClock=clq
 else:
  v=f.div(f.mul(w,f.sub(f.scale(t,4),f.scale(w,3))),f.sub(f.scale(t,6),f.scale(w,4)))
  cl=f.sub(f.one,v)
 c2=f.scale(f.add(f.scale(cl,2),f.one),Q(1,3));c3=f.add(cl,f.c(Q(1,2)))
 copen=cl if swapped else ch
 c4=f.div(f.mul(copen,f.sub(f.scale(c3,4),f.scale(copen,3))),f.sub(f.scale(c3,6),f.scale(copen,4)))
 c7=third(f,ch,cl,x[2]);c5,c6=(cl,ch)if swapped else (ch,cl)
 c=(f.zero,c1,c2,c3,c4,c5,c6,c7,x[2],x[4],x[3],x[1],ch,cl,c2,c1,f.one)
 # In the pair table, high and low clocks match regardless of opening order.
 pairs=[(1,15),(2,14),(hi,12),(lo,13)]
 weights=tuple(f.pint(P,f.zero,f.one)for P in f.cardinal(x))
 b=[f.zero]*17
 for i,j in [(0,0),(8,2),(9,4),(10,3),(11,1),(16,5)]:b[i]=weights[j]
 freeweights=[]
 for i,j in pairs:
  q=rational_near(b0[i]);b[i]=f.c(q);b[j]=f.c(-q);freeweights.append((i,str(q)))
 b=tuple(b)
 assert all(f.dot(b,[f.power(x,k)for x in c])==f.c(Q(1,k+1))for k in range(10))
 return f,c,b,pairs,c0,b0,A0,{'freeClockValues':{str(1):str(c1q),str(freeClockIndex):str(freeClock)},'freeOutputWeights':freeweights}
def preserve_scalar_order11(f,keys,rows,free,b,s):
 assert len(free)==1
 V=solve(f,rows,{free[0]:f.zero});W=solve(f,rows,{free[0]:f.one})
 A=[[(f.zero,)]*i for i in range(s)]
 for k,(i,j)in enumerate(keys):A[i][j]=(V[k],f.sub(W[k],V[k]))
 def trim(a):
  z=list(a)
  while z and not any(z[-1]):z.pop()
  return tuple(z)or (f.zero,)
 def add(a,b):
  n=max(len(a),len(b))
  return trim(f.add(a[i]if i<len(a)else f.zero,b[i]if i<len(b)else f.zero)for i in range(n))
 def sm(a):
  out=(f.zero,)
  for x in a:out=add(out,x)
  return out
 u=[(f.one,)]*s
 for n in range(1,12):
  R=sm(tuple(f.mul(a,x)for x in v)for a,v in zip(b,u))
  R=add(R,(f.c(-Q(1,math.factorial(n))),))
  if n<=10:assert R==(f.zero,)
  else:
   assert len(R)==2 and any(R[1])
   x=f.div(f.neg(R[0]),R[1])
   assert f.add(R[0],f.mul(x,R[1]))==f.zero
   return {free[0]:x}
  u=[sm(f.pmul(a,v)for a,v in zip(row,u))for row in A]

def rec(key,z,swapped,preserve_chain=True):
 f,c,b,pairs,c0,b0,A0,report=clock_weights(z,swapped)
 print(key,'clock discrepancy',discrepancy(f,c,c0),'weight',discrepancy(f,b,b0),'free',report,flush=True)
 keys,Eq,meta=identify(f,c,b,A0,c0,b0,pairs=pairs,p=10)
 print(key,'linear conditions',len(Eq),'variables',len(keys),flush=True)
 rows,free=eliminate(f,Eq,len(keys))
 print(key,'rank',len(rows),'free entries',[keys[j]for j in free],flush=True)
 freevalues={j:f.c(rational_near(A0[keys[j][0]][keys[j][1]]))for j in free}
 if key.startswith('Hairer') and preserve_chain:
  freevalues=preserve_scalar_order11(f,keys,rows,free,b,len(c))
  report['extraExactLinearOrder']=11
  report['extraChainConstraintDegree']=1
 V=solve(f,rows,freevalues)
 A=[[f.zero]*i for i in range(17)]
 for j,(i,l)in enumerate(keys):A[i][l]=V[j]
 T=tuple(map(tuple,A)),b;assert clocks(f.r,T)==c
 e=discrepancy(f,[a for row in T[0]for a in row],[a for row in A0 for a in row])
 print(key,'max coefficient difference',e,flush=True)
 assert e<1e-15
 report.update(maxClockDifference=discrepancy(f,c,c0),maxOutputWeightDifference=discrepancy(f,b,b0),maxADifference=e,freeEntries=[(keys[j],list(map(str,q)))for j,q in freevalues.items()],rank=len(rows),variables=len(keys))
 meta['rank']=len(rows);meta['freeLocations']=[keys[j]for j in free]
 data=dict(order=10,family='Hairer-Ono',**store(f.r,T))
 return data,report,meta
if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('--parse',type=Path);ap.add_argument('--just',choices=['Hairer10-nearby','Ono10'])
 a=ap.parse_args()
 IDs={'Hairer10-nearby':'rkh10','Ono10':'rko10'}
 if a.parse:dump('source-decimals.json',{k:parse(a.parse,id)for k,id in IDs.items()})
 S=json.load(open('source-decimals.json'));D={};R={};M={}
 for k in IDs:
  if a.just and a.just!=k:continue
  try:
   d,r,m=rec(k,S[k],k.startswith('Ono'));D[k]=d;R[k]=r;M[k]=m
  except ArithmeticError as e:print(k,'failed exact chart',e,flush=True);continue
 dump('exact-tables.json',D);dump('reconstructions.json',R);dump('linear-charts.json',M)
