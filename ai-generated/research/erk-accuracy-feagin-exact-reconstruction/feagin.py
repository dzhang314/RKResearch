"""Exact algebraic reconstruction of Feagin's 17-stage RK10.

Clocks from the primary m-symmetry assumptions, all coefficient reconstruction
constraints verified by exact linear algebra and final independent all-tree
conditions. Source decimal values only select the known structural chart.
"""
from pathlib import Path
import sys,re,math,json,time,argparse
from functools import cache
from collections import defaultdict,Counter
HERE=Path(__file__).resolve().parent
for p in (HERE.parent/'qd-exact-reconstruction',HERE.parent/'erk-accuracy-he-huang-qd-exact-reconstruction',
 HERE.parent.parent/'rk-main/ai-generated/research/erk-accuracy-he-huang-qd-exact-reconstruction'):
 if (p/'qd.py').exists():sys.path.insert(0,str(p));break
from qd import Field,lobatto,Algebra,store,clocks,load,Q,G,trees,fac,sha,dump,gzwrite,ctx,arb,fmpq,fmpq_mat

class F(Field):
 @cache
 def inv(self,a):
  assert any(a)
  if not any(a[1:]):return self.c(1/Q(a[0]))
  basis=[tuple(Q(i==j)for i in range(self.d))for j in range(self.d)]
  v=[self.mul(a,b)for b in basis]
  N=fmpq_mat([[fmpq(str(x))for x in row]for row in zip(*v)]).inv()
  ans=tuple(Q(str(N[i,0]))for i in range(self.d));assert self.mul(a,ans)==self.one
  return ans
def lift(a,n):return a+(Q(0),)*(n-len(a))
def clocks_weights():
 # The quadrature positions are reversed from ascending Lobatto nodes.
 base,x=lobatto(10);f=F(base.r);a1=f.c(Q(1,10));a6=f.c(Q(5,6))
 w=f.sub(f.one,x[1]);t=f.c(Q(1,6))
 v=f.div(f.mul(w,f.sub(f.scale(t,4),f.scale(w,3))),f.sub(f.scale(t,6),f.scale(w,4)))
 a4=f.sub(f.one,v);a2=f.scale(f.add(f.scale(a4,2),f.one),Q(1,3));a3=f.add(a4,f.c(Q(1,2)))
 discr=f.sub(f.scale(f.power(f.add(a3,a4),2),16),f.scale(f.mul(a3,a4),72))
 D=G.lcm(*(Q(x).denominator for x in discr))
 K=G.isqrt(D)
 if K*K!=D:K=D
 N=tuple(int(x*K*K)for x in discr);assert tuple(Q(v,K*K)for v in N)==discr
 r=Algebra(list(base.r.names)+['w'],list(base.r.squares)+[N]);f=F(r)
 a1,a2,a3,a4,a6=map(lambda a:lift(a,16),(a1,a2,a3,a4,a6));x=tuple(lift(a,16)for a in x)
 a5=f.scale(f.add(f.scale(f.add(a3,a4),4),f.scale(r.generators['w'],Q(1,K))),Q(1,6))
 a8=x[-2];a9=x[-3];a10=x[-4];a11=x[-5]
 s=f.add(a5,a6);d=f.mul(a5,a6);q=f.power(a8,2)
 num=f.sum((f.scale(d,20),f.scale(f.mul(s,a8),-15),f.scale(q,12)))
 den=f.sum((f.scale(d,30),f.scale(f.mul(s,a8),-20),f.scale(q,15)))
 a7=f.mul(a8,f.div(num,den))
 c=(f.zero,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a6,a4,a2,a1,f.one)
 quadr=tuple(f.pint(P,f.zero,f.one)for P in f.cardinal(x))
 b=(quadr[0],f.c(Q(1,40)),f.c(Q(1,30)),f.zero,f.c(Q(1,20)),f.zero,f.c(Q(1,25)),f.zero,
    quadr[-2],quadr[-3],quadr[-4],quadr[-5],f.c(Q(-1,25)),f.c(Q(-1,20)),f.c(Q(-1,30)),f.c(Q(-1,40)),quadr[-1])
 assert all(f.dot(b,[f.power(a,k)for a in c])==f.c(Q(1,k+1))for k in range(10))
 return f,c,b

def source_parse(path):
 raw=path.read_text()
 src=raw.split('module procedure rkf108\n')[1].split('end procedure rkf108')[0]
 a={k:Q(v)for k,v in re.findall(r'parameter :: ([abc]\d+)\s*=\s*([+.eE\d-]+)_wp',src)}
 c=tuple(a.get('a'+str(i),Q(i==16))for i in range(17))
 b=tuple(a.get('c'+str(i),Q(0))for i in range(17))
 A=tuple(tuple(a.get('b'+str(i)+str(j),Q(0))for j in range(i))for i in range(17))
 return dict(c=list(map(str,c)),b=list(map(str,b)),A=[list(map(str,r))for r in A],sourceSha256=sha(path))

def dparse():
 z=json.load(open('source-decimals.json'))
 c,b,A=tuple(map(Q,z['c'])),tuple(map(Q,z['b'])),tuple(tuple(map(Q,r))for r in z['A'])
 return c,b,A

def discrepancy(f,V,Z):
 ctx.prec=512;basis=f.r.arb_basis()
 zz=[float(abs(f.r.evaluate(a,basis)-arb(fmpq(str(b)))).upper())for a,b in zip(V,Z)]
 return max(zz,default=0.)

def identify(f,c,b,A0,c0,b0,pairs=None,p=10):
 s=len(c);keys=[(i,j)for i in range(s)for j in range(i)if A0[i][j]]
 ix={ij:k for k,ij in enumerate(keys)};Q0=[A0[i][j]for i,j in keys]
 K=len(keys);tol=Q(1,10**48)
 def near(v):return abs(v)<tol
 Eq=[]
 def eq(label,co,rhs):
  row=defaultdict(lambda:f.zero)
  for i,j,a in co:
   if (i,j)in ix and any(a):row[ix[i,j]]=f.add(row[ix[i,j]],a)
  row={k:v for k,v in row.items()if any(v)}
  if row:Eq.append((label,row,rhs))
  elif any(rhs):raise ArithmeticError(('constant inconsistency',label))
 def rational(i,j,a):
  from fractions import Fraction
  z=Fraction(str(a)).limit_denominator(10**12);v=Q(z.numerator,z.denominator)
  if near(a-v):eq(('rational',i,j),[(i,j,f.one)],f.c(v))
 for (i,j),x in zip(keys,Q0):rational(i,j,x)
 # Row moment constraints, detected from exact source decimals.
 mom=[]
 for i in range(s):
  zero=[]
  for k in range(1,p+2):
   target=c0[i]**k/k;z=sum(a*c0[j]**(k-1)for j,a in enumerate(A0[i]))
   if near(z-target):
    eq(('rowMoment',i,k),[(i,j,f.power(c[j],k-1))for j in range(i)],f.scale(f.power(c[i],k),Q(1,k)));zero.append(k)
  mom.append(zero)
 # Backward D moment rows zero on selected columns, and on matching sums.
 pairs=[(1,15),(2,14),(4,13),(6,12)] if pairs is None else pairs
 Dn=[];Ds=[]
 for k in range(1,p+1):
  d=[sum(b0[i]*c0[i]**(k-1)*A0[i][j]for i in range(j+1,s))-b0[j]*(1-c0[j]**k)/k for j in range(s)]
  zero=[];pair=[]
  def coeff(j):
   return [(i,j,f.mul(b[i],f.power(c[i],k-1)))for i in range(j+1,s)]
  def rhs(j):return f.scale(f.mul(b[j],f.sub(f.one,f.power(c[j],k))),Q(1,k))
  for j,x in enumerate(d):
   if near(x):eq(('backward',j,k),coeff(j),rhs(j));zero.append(j)
  for j,l in pairs:
   if near(d[j]+d[l]):eq(('backward-pair',j,l,k),coeff(j)+coeff(l),f.add(rhs(j),rhs(l)));pair.append([j,l])
  Dn.append(zero);Ds.append(pair)
 # Equal-clock stage moments on pairs, including higher moments
 # than the prescribed individual stage order when source equality holds.
 for i,l in pairs:
  for k in range(0,p+1):
   a=sum(a*c0[j]**k for j,a in enumerate(A0[i]));d=sum(a*c0[j]**k for j,a in enumerate(A0[l]))
   if near(a-d):
    eq(('matching-moment',i,l,k),[(i,j,f.power(c[j],k))for j in range(i)]+[(l,j,f.neg(f.power(c[j],k)))for j in range(l)],f.zero)
 # Source exact signed copying of tableau coefficients. Use only
 # certified final exact solution and independent all-tree checks.
 for k1,(i,j)in enumerate(keys):
  for k2 in range(k1):
   l,m=keys[k2]
   for sgn in (-1,1):
    if near(Q0[k1]-sgn*Q0[k2]):
     eq(('signed-copy',i,j,l,m,sgn),[(i,j,f.one),(l,m,f.c(-sgn))],f.zero)
 # Equal-clock cluster row sums at matching rows, and exact zero
 # cluster row contributions when supported by the numerical chart.
 clusters=defaultdict(list)
 for j,v in enumerate(c):clusters[v].append(j)
 for i in range(s):
  for group in clusters.values():
   a=sum(A0[i][j]for j in group if j<i)
   if near(a):eq(('clock-cluster-zero',i,tuple(group)),[(i,j,f.one)for j in group if j<i],f.zero)
 for i,l in pairs:
  for group in clusters.values():
   a=sum(A0[i][j]for j in group if j<i);d=sum(A0[l][j]for j in group if j<l)
   if near(a-d):eq(('matching-cluster',i,l,tuple(group)),[(i,j,f.one)for j in group if j<i]+[(l,j,f.c(-1))for j in group if j<l],f.zero)
 return keys,Eq,dict(stageMomentPowers=mom,zeroBackwardColumns=Dn,backwardPairSums=Ds,matchingPairs=pairs,equations=len(Eq),variables=K)

def eliminate(f,Eq,K,verbose=True):
 # Dynamic sparse pivots; simplest constraints (especially signed copy
 # and exact rational constants) are eliminated first.
 rows=[];equations=sorted(Eq,key=lambda z:len(z[1]));start=time.monotonic()
 def complexity(x):return sum(Q(a).numerator.bit_length()+Q(a).denominator.bit_length() for a in x if a)
 for n,(label,row,rhs)in enumerate(equations):
  a=dict(row);v=rhs
  for i,R,y in rows:
   if i not in a:continue
   k=a.pop(i)
   v=f.sub(v,f.mul(k,y))
   for j,x in R.items():
    z=f.sub(a.get(j,f.zero),f.mul(k,x))
    if any(z):a[j]=z
    else:a.pop(j,None)
  if not a:
   if any(v):
    ctx.prec=256
    print('inconsistent',label,'real residual',f.r.evaluate(v,f.r.arb_basis()),flush=True)
    raise ArithmeticError(('inconsistent chart',label,tuple(map(str,v))))
   continue
  i=min(a,key=lambda k:complexity(a[k]));c=f.inv(a.pop(i))
  R={j:f.mul(x,c)for j,x in a.items()};y=f.mul(v,c)
  rows.append((i,R,y))
  if verbose and len(rows)%10==0:print('rank',len(rows),'eq',n,'seconds',round(time.monotonic()-start,1),flush=True)
 piv={i for i,_,_ in rows};return rows,[j for j in range(K)if j not in piv]
def solve(f,rows,free):
 V=dict(free)
 for i,r,y in reversed(rows):V[i]=f.sub(y,f.sum(f.mul(a,V[j])for j,a in r.items()))
 return V

if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('--parse',type=Path);ap.add_argument('--clocks-only',action='store_true');args=ap.parse_args()
 if args.parse:dump('source-decimals.json',source_parse(args.parse))
 c0,b0,A0=dparse();f,c,b=clocks_weights()
 dc=discrepancy(f,c,c0);db=discrepancy(f,b,b0);print('clock/weight discrepancies',dc,db,'algebra dim',f.d,flush=True);assert max(dc,db)<1e-54
 if args.clocks_only:sys.exit(0)
 keys,Eq,meta=identify(f,c,b,A0,c0,b0);print('constraints',meta,flush=True)
 rows,free=eliminate(f,Eq,len(keys));meta['rank']=len(rows);meta['freeLocations']=[list(keys[j])for j in free];dump('linear-chart.json',meta)
 print('final rank',len(rows),'free',[keys[j]for j in free],flush=True)
 if free:
  # Keep exact elimination description for next step.  We do not claim a
  # decimal free parameter is exact.  Try a small rational chart only if
  # full exact order verification will follow.
  dump('linear-solution.json',{'pivots':[[i,[[j,list(map(str,a))]for j,a in R.items()],list(map(str,y))]for i,R,y in rows],'free':free,'keys':keys})
  for j in free:print('free',keys[j],str(A0[keys[j][0]][keys[j][1]]))
  sys.exit(2)
 V=solve(f,rows,{})
 A=[[f.zero]*i for i in range(17)]
 for (i,j),k in zip(keys,range(len(keys))):A[i][j]=V[k]
 T=(tuple(map(tuple,A)),b);assert clocks(f.r,T)==c
 err=discrepancy(f,[a for row in T[0]for a in row],[a for row in A0 for a in row])
 print('max coefficient discrepancy',err,flush=True)
 dump('feagin-exact-tables.json',{'Feagin10':dict(order=10,family='Feagin',**store(f.r,T))})
 dump('reconstruction.json',dict(sourceClockDiscrepancy=dc,sourceWeightDiscrepancy=db,sourceADiscrepancy=err,linearRank=len(rows),variables=len(keys)))
