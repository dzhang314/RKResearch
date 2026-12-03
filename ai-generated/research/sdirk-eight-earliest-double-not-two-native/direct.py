"""Independently enumerate literal chronological tap matrices; no symbolic package."""
from itertools import product,combinations
def mul(A,v):return [sum(x*y for x,y in zip(row,v)) for row in A]
def sub(x,y):return [a-b for a,b in zip(x,y)]
def plus(x,y):return [a+b for a,b in zip(x,y)]
def prod(x,y):return [a*b for a,b in zip(x,y)]
def sc(k,x):return [k*y for y in x]
n=6;seen=admitted=unconstrained=0
for t,a,b,d,e,g in product((-2,-1,1,2),(-2,-1,0,1,2),(-2,-1,0,1,2),(-3,-2,-1,0,1,2,3),(-3,-2,-1,0,1,2,3),(-1,2)):
 N=[[0]*n for _ in range(n)]
 N[1][0]=t;N[2][0]=d;N[2][1]=a;N[3][0]=e;N[3][1]=b
 # Genuine strictly lower extra edges and late rows do not get truncated
 # when comparing the original and shifted cubic at *every* coordinate.
 N[4][:4]=[e,-a,b,d];N[5][:5]=[-b,d,e,a,1]
 A=[[x+(g if i==j else 0) for j,x in enumerate(row)] for i,row in enumerate(N)]
 c=mul(A,[1]*n);h=mul(N,[1]*n); nh=mul(N,h)
 raw=sub(sc(2,mul(A,prod(c,c))),plus(mul(A,mul(A,c)),prod(c,mul(A,c))))
 shifted=sub(sc(2,mul(N,prod(h,h))),plus(mul(N,nh),prod(h,nh)))
 assert raw==shifted
 ht=[0]*n
 for i,row in enumerate(N):ht[i]=max([0]+[ht[j]+1 for j in range(i)if row[j]])
 for i in (2,3):
  sf=N[i][1]
  assert raw[i]==sf*t*(2*t-h[i])
  if ht[i]==2:
   seen+=1;assert sf
   if raw[i]==0:admitted+=1;assert c[i]-g==2*(c[1]-g)
  elif raw[i]==0 and h[i]!=2*t:unconstrained+=1
 assert not(ht[2]==ht[3]==2 and raw[2]==raw[3]==0 and c[2]!=c[3])
assert admitted and unconstrained
pairs=list(combinations(range(1,7),2))
print('tested second-height row reads:',seen,'satisfying the true row equation:',admitted)
print('non-second-height zero-residual rows with a different clock:',unconstrained)
print('excluded doubled-height pairs:',[a for a in pairs if a[0]==2])
print('remaining doubled-height pairs:',[a for a in pairs if a[0]!=2])
