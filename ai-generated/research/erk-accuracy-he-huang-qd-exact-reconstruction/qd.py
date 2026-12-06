"""Exact Lagrange reconstruction of He--Huang standard QD tables.

Independent arithmetic implementation. Reuse exact quadratic algebra and tree
catalogue from the previous external-family packet; do not execute authors'
numerical software.
"""
from pathlib import Path
import sys,argparse,csv,math,json,time,gzip,hashlib
from functools import cache
HERE=Path(__file__).resolve().parent
# Published sibling preferred, development-lane fallback.
for path in (HERE.parent/'erk-accuracy-external-exact-high-orders',HERE.parent/'external-exact-tableaux/deliverable',
             HERE.parent.parent/'rk-main/ai-generated/research/erk-accuracy-external-exact-high-orders',
             HERE.parent.parent.parent/'rk-accuracy-factors-lane/external-exact-tableaux/deliverable'):
 if (path/'algebra.py').is_file():sys.path.insert(0,str(path));break
else:pass # a separately located prior packet can be provided on PYTHONPATH
from algebra import Algebra,store,clocks,load,exact_weights,roundT
from core import Q,G,trees,fac,sym,sha,dump,gzwrite
from flint import fmpq,fmpq_mat,arb,ctx

class Field:
 def __init__(self,r):
  self.r=r;self.zero=r.zero;self.one=r.one;self.d=r.d
 def add(self,a,b):return self.r.add(a,b)
 def sub(self,a,b):return self.r.sub(a,b)
 def neg(self,a):return self.r.neg(a)
 def mul(self,a,b):return self.r.mul(a,b)
 def scale(self,a,z):return self.r.scale(a,Q(z))
 def sum(self,V):return self.r.sum(V)
 def prod(self,V):return self.r.prod(V)
 def dot(self,A,B):return self.r.dot(A,B)
 def c(self,x):return self.r.const(Q(x))
 @cache
 def inv(self,a):
  assert any(a)
  if not any(a[1:]):return self.c(1/Q(a[0]))
  basis=[tuple(Q(i==j)for i in range(self.d))for j in range(self.d)]
  v=[self.mul(a,b)for b in basis]
  M=fmpq_mat([[fmpq(str(x))for x in row]for row in zip(*v)])
  ans=tuple(Q(str(M.inv()[i,0]))for i in range(self.d))
  assert self.mul(a,ans)==self.one
  return ans
 def div(self,a,b):return self.mul(a,self.inv(b))
 @cache
 def power(self,a,k):
  assert k>=0
  if k==0:return self.one
  if k==1:return a
  u=self.power(a,k//2);v=self.mul(u,u)
  return self.mul(v,a)if k%2 else v
 def pmul(self,a,b):
  z=[self.zero]*(len(a)+len(b)-1)
  for i,x in enumerate(a):
   for j,y in enumerate(b):z[i+j]=self.add(z[i+j],self.mul(x,y))
  return tuple(z)
 def peval(self,a,x):
  z=self.zero
  for u in reversed(a):z=self.add(self.mul(z,x),u)
  return z
 def pint(self,a,x,y): # integral from x to y
  return self.sum(self.scale(self.mul(u,self.sub(self.power(y,j),self.power(x,j))),Q(1,j))for j,u in enumerate(a,1))
 @cache
 def cardinal(self,nodes):
  out=[]
  for i,a in enumerate(nodes):
   p=(self.one,);D=self.one
   for j,b in enumerate(nodes):
    if i!=j:
     p=self.pmul(p,(self.neg(b),self.one));D=self.mul(D,self.sub(a,b))
   D=self.inv(D);out.append(tuple(self.mul(v,D)for v in p))
  for i,a in enumerate(nodes):
   assert [self.peval(v,a)for v in out]==[self.c(i==j)for j in range(len(nodes))]
  return tuple(out)

def lobatto(p):
 if p==4:r=Algebra([],[]);xs=['0','1/2','1']
 elif p==6:r=Algebra(['x'],[[5]]);xs=['0','(5-x)/10','(5+x)/10','1']
 elif p==8:r=Algebra(['x'],[[21]]);xs=['0','(7-x)/14','1/2','(7+x)/14','1']
 elif p==10:
  r=Algebra(['x','y','z'],[[7],[147,42],[147,-42,0,0]])
  xs=['0','(21-y)/42','(21-z)/42','(21+z)/42','(21+y)/42','1']
 elif p==12:
  r=Algebra(['x','y','z'],[[15],[495,66],[495,-66,0,0]])
  xs=['0','(33-y)/66','(33-z)/66','1/2','(33+z)/66','(33+y)/66','1']
 else:raise ValueError(p)
 return Field(r),tuple(map(r.expr,xs))

def construct(p):
 f,x=lobatto(p);r=p//2-1
 # r = number of internal Lobatto nodes; nonnegative output weights.
 w=tuple(f.pint(P,f.zero,f.one)for P in f.cardinal(x))
 for k in range(p):assert f.dot(w,[f.power(z,k)for z in x])==f.c(Q(1,k+1))
 c=[x[0]];b=[w[0]];groups={};late={}
 def append(values,weights):
  i=len(c);c.extend(values);b.extend(weights);return tuple(range(i,len(c)))
 for j in range(1,r):groups[j]=append(x[1:j+1],[f.zero]*j)
 desc=x[-2:0:-1];v=w[-2:0:-1]
 share=tuple(f.scale(a,Q(1,r-i+1))for i,a in enumerate(v))
 G0=append(desc,share)
 for j in range(r,0,-1):late[j]=append(desc[:j],share[:j])
 last=append([f.one],[w[-1]])[0]
 s=len(c);assert s==p*(p-2)//4+2
 A=[[f.zero]*s for _ in range(s)]
 # 1. Non-ghost columns of D groups. Backward cardinal integrals
 # enforce the d_0,...,d_{j-1} components to be zero in group j.
 for j in range(1,r+1):
  rows=late.get(j-1,())+(last,)
  pol=f.cardinal(tuple(c[k]for k in rows))
  for col in late[j]:
   for i,P in zip(rows,pol):
    A[i][col]=f.div(f.mul(b[col],f.pint(P,c[col],f.one)),b[i])
    if i!=last:
     k=late[j].index(col)
     A[i][G0[k]]=f.neg(A[i][col]) # exact within-cluster cancellation
 # 2. Solve cluster totals. Each earlier non-top-group row has
 # zero cluster sum; top group and final row supply backward integral.
 rows=late[r]+(last,)
 pol=f.cardinal(tuple(c[k]for k in rows))
 for k,col in enumerate(G0):
  for i,P in zip(rows,pol):
   a=f.div(f.mul(v[k],f.pint(P,c[col],f.one)),b[i])
   if i==last:
    a=f.sub(a,f.sum(A[last][late[j][k]]for j in range(k+1,r+1)))
   A[i][col]=a
 # 3. Early Q groups. Small forward interpolation integrates row
 # moments precisely through degree j-1 for every row in group j.
 for j,rows in groups.items():
  cols=(0,)+groups.get(j-1,())
  pol=f.cardinal(tuple(c[k]for k in cols))
  for i in rows:
   for k,P in zip(cols,pol):A[i][k]=f.pint(P,f.zero,c[i])
 # 4. Remaining rows integrate through degree r-1. The D-block
 # effects are subtracted using the same Lagrange cardinal polynomials.
 cols=(0,)+groups.get(r-1,())
 pol=f.cardinal(tuple(c[k]for k in cols))
 for i in range(G0[0],s):
  for k,P in zip(cols,pol):
   z=f.pint(P,f.zero,c[i])
   z=f.sub(z,f.sum(f.mul(A[i][j],f.peval(P,c[j]))for j in range(G0[0],i)if any(A[i][j])))
   A[i][k]=z
 assert all(not any(A[i][j])for i in range(s)for j in range(i,s))
 T=(tuple(tuple(row[:i])for i,row in enumerate(A)),tuple(b))
 assert clocks(f.r,T)==tuple(c)
 return f,T,tuple(c),dict(Q=groups,D=late,ghost=G0,endpoint=last)

def structural(f,T,c,Z,p):
 """Check the exact nested Q/D constraints independent of tree recursion."""
 A,b=T;s=len(b);full=tuple(row+(f.zero,)*(s-i)for i,row in enumerate(A));r=p//2-1;QG=Z['Q'];D=Z['D'];H=Z['ghost'];end=Z['endpoint']
 def Qset(k):return {i for j in range(1,k)for i in QG[j]}
 def Dtest(row,k):
  allow=set(H)|{i for j in range(1,k)for i in D[j]} if k>1 else set()
  assert all(not any(v)for i,v in enumerate(row)if i not in allow)
  for z,g in enumerate(H):
   assert f.sum([row[g]]+[row[D[j][z]]for j in range(z+1,r+1)if j<k])==f.zero
 # Q defects A c^{k-1} - c^k/k
 for k in range(1,r+1):
  a=Qset(k);v=[f.sub(f.dot(row,[f.power(x,k-1)for x in c]),f.scale(f.power(c[i],k),Q(1,k)))for i,row in enumerate(full)]
  assert all(not any(v[i])for i in range(s)if i not in a)
  assert all(not any(b[i])for i in a)
  if k<r:
   for j in a:
    assert all(not any(full[i][j])for i in range(s)if i not in Qset(k+1))
 for k in range(1,r+2):
  # Row d_{k-1}.
  v=tuple(f.sub(f.sum(f.mul(f.mul(b[i],f.power(c[i],k-1)),full[i][j])for i in range(s)),
       f.scale(f.mul(b[j],f.sub(f.one,f.power(c[j],k))),Q(1,k)))for j in range(s))
  Dtest(v,k)
 for j in range(1,r):
  for z,i in enumerate(D[j]):
   v=[f.sub(a,b)for a,b in zip(full[i],full[H[z]])];Dtest(v,j+2)
 return dict(QDefectsChecked=r,DDefectsChecked=r+1,DDifferenceRowsChecked=r*(r-1)//2,quadratureChecked=p)

def compare_csv(f,T,c,source):
 """Exact algebraic enclosure minus the author's decimal export; not all
 decimal digits are claimed correctly rounded."""
 raw=gzip.decompress(source.read_bytes()) if source.suffix=='.gz' else source.read_bytes()
 data=[list(map(Q,row))for row in list(csv.reader(raw.decode().splitlines()))[1:]]
 if (HERE/'author-exports.json').exists():
  meta=json.load(open(HERE/'author-exports.json'))[str(next(k for k in (4,6,8,10,12)if k*(k-2)//4+2==len(c)))]
  assert hashlib.sha256(raw).hexdigest()==meta['sha256']
  assert hashlib.sha1(('blob '+str(len(raw))+'\0').encode()+raw).hexdigest()==meta['gitBlob']
 assert len(data)==len(c)and all(len(row)==len(c)+2 for row in data)
 ctx.prec=768;basis=f.r.arb_basis();D=arb(0);dmax=0.;where=None;nonzero_dec_at_exactzero=[]
 for i,(row,z,t)in enumerate(zip(T[0],c,data)):
  X=(z,)+row+(f.zero,)*(len(c)-i)+(T[1][i],)
  for j,(a,b)in enumerate(zip(X,t)):
   v=f.r.evaluate(a,basis)-arb(fmpq(str(b)))
   d=float(abs(v).upper())
   if d>dmax:dmax=d;where=[i,j]
   if not any(a)and b:nonzero_dec_at_exactzero.append([i,j,str(b)])
 assert dmax<1e-135,(source,dmax,where)
 return dict(sourceSha256=hashlib.sha256(raw).hexdigest(),maxAbsoluteDiscrepancyUpper=dmax,zeroLocationsWithNonzeroDecimal=len(nonzero_dec_at_exactzero),
             maximalDiscrepancyLocation=where,entriesCompared=len(c)*(len(c)+2))

def main():
 ap=argparse.ArgumentParser();ap.add_argument('p',nargs='*',type=int,default=[4,6,8,10,12])
 a=ap.parse_args();Z={};R={}
 for p in a.p:
  f,T,c,H=construct(p);print('constructed',p,'stages',len(c),flush=True)
  z=structural(f,T,c,H,p);rows=list(HERE.glob(f'p{p}-author.csv.gz')) or list(HERE.glob(f'p{p}_*-private.csv'))
  if rows:z['authorExport']=compare_csv(f,T,c,rows[0])
  z['stageGroups']=H
  Z[f'HeHuangQD{p}']=dict(order=p,family='He-Huang QD',**store(f.r,T));R[str(p)]=z
  print(p,z,flush=True)
  dump('qd-exact-tables.json',Z);dump('qd-construction-checks.json',R)
if __name__=='__main__':main()
