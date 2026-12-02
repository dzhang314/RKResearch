"""Independent tree census, pair evaluation basis, and two literal 13-row split-field checks."""
from pathlib import Path
from itertools import combinations_with_replacement,product
from functools import lru_cache
import json,gzip,sys
here=Path(__file__).resolve().parent.parent/'sdirk-nine-thirteen-real-upper';sys.path.insert(0,str(here))
@lru_cache(None)
def trees(n):
 if n==1:return ('()',)
 @lru_cache(None)
 def weights(total,s):
  if total==0:return ((),)
  return tuple((j,)+t for j in range(s,total+1)for t in weights(total-j,j))
 out=[]
 for sizes in weights(n-1,1):
  gr=[tuple(combinations_with_replacement(trees(k),sizes.count(k)))for k in sorted(set(sizes))]
  for t in product(*gr):out.append('('+''.join(c for chunk in t for c in chunk)+')')
 return tuple(out)
def children(s):
 v=[];d=0;st=0
 for j,c in enumerate(s[1:-1],1):
  if c=='(':
   if not d:st=j
   d+=1
  else:
   d-=1
   if not d:v.append(s[st:j+1])
 return v
def alltrees(one,action,multiply,weight,eq,name):
 vals={};density={};counts=[]
 for n in range(1,10):
  fs=trees(n);assert len(fs)==len(set(fs));counts.append(len(fs))
  for t in fs:
   a=one;d=n
   for c in children(t):d*=density[c];a=multiply(a,vals[c])
   assert eq(d*weight(a),1),(name,n,t)
   if n<9:vals[t]=action(a)
   density[t]=d
 assert counts==[1,1,2,4,9,20,48,115,286];xx=action(one);b=one
 for _ in range(9):b=multiply(b,xx)
 assert not eq(10*weight(b),1)
 print(name,'all 486 original tree densities exact; 10 times ninth abscissa moment differs from 1')
def original(J):
 from tower import F,q,decode as dec
 o,e=F(0),F(1);dims=[len(k)for k in J['clock_blocks']];N=[[dec(x)for x in row]for row in J['N']];G=F(1)/(7*q+2)
 # Express each pair physically as m+s sqrt(D) and m-s sqrt(D), with multiplication
 # (m,s)(n,t)=(mn+D st,mt+ns). D=(r1-r2)^2/4 is a base-field scalar.
 groups=[];b=[];T=[[F(i==j)for j in range(13)]for i in range(13)];Ti=[[F(i==j)for j in range(13)]for i in range(13)];i=0
 for nd,co,ww in zip(dims,J['clock_blocks'],J['b']):
  ww=list(map(dec,ww))
  if nd==1:groups.append((i,None));b.append(ww[0])
  else:
   pp,s=map(dec,co);m=s/2;D=m*m-pp;groups.append((i,D));T[i][i+1]=m;Ti[i][i+1]=-m;b.extend([2*(ww[0]+m*ww[1]),2*D*ww[1]])
  i+=nd
 def mm(A,B):
  return [[sum((v*w for v,w in zip(row,col)if not(v.is_zero()or w.is_zero())),o)for col in zip(*B)]for row in A]
 A=mm(mm(T,N),Ti);A=[[G*(t+int(i==j))for j,t in enumerate(r)]for i,r in enumerate(A)]
 one=[]
 for i,D in groups:one.extend([e]if D is None else [e,o])
 def mul(a,c):
  r=[]
  for i,D in groups:
   if D is None:r.append(a[i]*c[i])
   else:r.extend([a[i]*c[i]+D*a[i+1]*c[i+1],a[i]*c[i+1]+a[i+1]*c[i]])
  return r
 def act(v):return [sum((a*b for a,b in zip(row,v)if not(a.is_zero()or b.is_zero())),o)for row in A]
 alltrees(one,act,mul,lambda v:sum((a*c for a,c in zip(b,v)),o),lambda a,n:(a-n).is_zero(),'original invariant means/contrasts')
def literal(J,p,q,z):
 from flint import fq_default_ctx as FC,fq_default_poly_ctx as PC
 F=FC(p,2,fq_type='FQ_NMOD');C=PC(F);o,e=F(0),F(1)
 def dec(v):
  sm=0
  for row in v[::-1]:
   den,*co=row;h=0
   for n in co[::-1]:h=(h*q+n)%p
   sm=(z*sm+h*pow(den,-1,p))%p
  return F(sm)
 def zero(x):return x==o
 gamma=F(pow((7*q+2)%p,-1,p));N=[[dec(v)for v in row]for row in J['N']];hs=[];b=[];blocks=[]
 for c,ww in zip(J['clock_blocks'],J['b']):
  cs=list(map(dec,c));w=list(map(dec,ww))
  if len(cs)==1:roots=cs
  else:
   rr=C([cs[0],-cs[1],e]).roots();assert len(rr)==2 and [m for _,m in rr]==[1,1];roots=[r for r,_ in rr]
  blocks.append(roots);hs+=roots;b.extend([w[0]+(r*w[1]if len(w)==2 else o)for r in roots])
 old=0;A=[]
 for bl in blocks:
  for h in bl:
   row=N[old]if len(bl)==1 else [u+h*v for u,v in zip(N[old],N[old+1])];i=0;a=[]
   for b0 in blocks:
    if len(b0)==1:a.append(row[i])
    else:
     a1,b1=b0;u,v=row[i:i+2];a.extend([(b1*u-v)/(b1-a1),(v-a1*u)/(b1-a1)])
    i+=len(b0)
   i=len(A);a=[gamma*(v+int(i==j))for j,v in enumerate(a)];assert all(zero(v)for v in a[i+1:])and a[i]==gamma and sum(a,o)==gamma*(e+h);A.append(a)
  old+=len(bl)
 alltrees([e]*13,lambda v:[sum((a*b for a,b in zip(row,v)),o)for row in A],lambda a,b:[x*y for x,y in zip(a,b)],lambda v:sum((a*c for a,c in zip(b,v)),o),lambda a,n:a==F(n),'literal F_'+str(p)+'^2')
if __name__=='__main__':
 J=json.loads(gzip.decompress((here/'tableau.json.gz').read_bytes()))
 if '--literal-only'not in sys.argv:original(J)
 literal(J,233,85,189);literal(J,65537,3669,46397)
