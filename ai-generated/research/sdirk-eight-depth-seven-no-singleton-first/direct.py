"""Independent literal cut search and Vandermonde solves at two split controls; not required for the original-field implication."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from itertools import product
from math import factorial,comb
from functools import lru_cache
import json,os
R=Path(__file__).resolve().parent;old=SourceFileLoader('raw',str(R.parent/'sdirk-eight-ten-stage-depth-seven-finite-real-diagonals/direct.py')).load_module()
def test(p,g):
 def inv(x):return pow(x%p,-1,p)
 @lru_cache(None)
 def raw(s):return old.hor(old.raw(s),g)%p
 def W(ms):
  w=0
  for flags in product([0,1],repeat=len(ms)):
   a=list('AAAAAAA');v=1
   for (slot,c),b in zip(ms,flags):a[slot]='I' if b else 'C';v*=(-c if b else 1)
   w+=v*raw(''.join(a))
  return w%p
 L=W(());S=[1,2,3,4];assert L
 def cov(x,l,r):
  l=tuple((S[i],x[i]) for i in l);r=tuple((S[i]-1,x[i]) for i in r);return (L*W(l+r)-W(l)*W(r))%p
 def vp(a,b):return [k for k in range(p) if not (a+b*k)%p]
 opts=[]
 for a in range(p):
  t=(a-g)%p;B=(g*g+2*g*t-t*t)%p
  if not t or ((3*t-2*g)*g*g*W(((1,a),))-(4*t*g*g-B*(2*g-t))*L)%p:continue
  x=[a,(2*a-g)%p,0,0];branches=[]
  for k in (2,3):
   x[k]=0;r0=cov(x,[0],[k]);x[k]=1;r1=cov(x,[0],[k]);branches.append(vp(r0,r1-r0))
  for c,d in product(*branches):
   x[2:]=[c,d]
   if not any(cov(x,l,r) for l,r in [([1],[3]),([0],[2,3]),([0,1],[3])]):opts.append((g,*x))
 assert len(opts)==1;cs=opts[0];assert len(set(cs))==5
 def gauss(A,b):
  n=len(b);A=[[(z%p) for z in r]+[h%p] for r,h in zip(A,b)]
  for i in range(n):
   j=next(j for j in range(i,n) if A[j][i]);A[i],A[j]=A[j],A[i];k=inv(A[i][i]);A[i]=[a*k%p for a in A[i]]
   for j in range(n):
    if j!=i: k=A[j][i];A[j]=[(x-k*y)%p for x,y in zip(A[j],A[i])]
  return [r[-1] for r in A]
 weights=[];rows=[]
 for j in range(5):
  r=7-j;B0=[sum(comb(r,i)*(-g)**(r-i)*(40320*factorial(k)//factorial(k+i+1)) for i in range(r+1))%p for k in range(j+1)]
  assert B0==[raw('C'*k+'A'*r) for k in range(j+1)];w=gauss([[pow(c,k,p) for c in cs[:j+1]] for k in range(j+1)],B0)
  a=[(weights[-1][k]-sum(w[i]*rows[i][k] for i in range(k+1,j)))*inv(w[-1])%p for k in range(j)] if j else [];assert sum(a)%p==(cs[j]-g)%p;weights.append(w);rows.append(a)
  assert all(sum(w[i]*rows[i][k] for i in range(k+1,j+1))%p==weights[j-1][k] for k in range(j))
 ac=[(g*c+sum(a*z for a,z in zip(r,cs)))%p for c,r in zip(cs,rows)];v=sum(w*(4*a*a-4*c*c*a+c**4) for w,a,c in zip(weights[4],ac,cs))*inv(4)%p;assert v=={101:90,103:86}[p]
 print('literal',p,g,'unique finite control clocks',cs,'quadrature-propagated rows',rows,'signed final row',weights[-1],'true scaled defect-square',v)
 return {'p':p,'g':g,'c':cs,'rows':rows,'weights':weights,'moment':v}
if __name__=='__main__':
 v=[test(101,17),test(103,3)];s=json.dumps(v,separators=(',',':'),sort_keys=True)+'\n';f=R/'controls.json'
 if os.environ.get('RK8_EMIT')=='1':f.write_text(s)
 else:assert f.read_text()==s
