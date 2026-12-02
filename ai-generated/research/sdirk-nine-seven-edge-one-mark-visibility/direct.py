"""Independent graph fixtures, direct row-span and adversarial invisible-vertex continuations."""
from fractions import Fraction as F
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def rank(rows):
 a=[list(map(F,r))for r in rows];row=0
 for j in range(len(a[0])):
  t=next((i for i in range(row,len(a))if a[i][j]),None)
  if t is None:continue
  a[row],a[t]=a[t],a[row];b=a[row];v=b[j]
  for i in range(row+1,len(a)):
   k=a[i][j]/v
   if k:a[i]=[x-k*y for x,y in zip(a[i],b)]
  row+=1
 return row
def go(l,k):
 R=[]
 for j in range(8):
  R.append((j,7-j,False))
  if 0<j<7 and j!=k:R.append((j,6-j if l<=j<k else 7-j,l<=j<k))
 n=13;N=[[F()for _ in R]for _ in R];H=[]
 for i,(j,h,off)in enumerate(R):
  donors=[t for t,(f,r,_)in enumerate(R)if f<j and r>h];x=F(0)if i==0 else F(10+i)
  if donors:
   taps=[1+(3*i+7*t)%9 for t in donors]
   for a,b in zip(donors,taps):N[i][a]=x*b/sum(taps)
  H.append(sum(N[i]))
 b=[F((i+1)%3-1)for i in range(12)]+[F(3)]
 def ap(s):return [dot(s,z)for z in zip(*N)]
 def hm(s):return [a*v for a,v in zip(H,s)]
 def pn(s,n):
  for _ in range(n):s=ap(s)
  return s
 R0=[pn(b,j)for j in range(8)];assert sum(R0[7])
 result=[]
 for m in range(l,k+1):
  vs=[[b[i]for i in range(n)]];left=[b]
  for d in range(7-m):
   left=[f(s)for s in left for f in(ap,hm)];vs+=left
  ids=[i for i,(j,h,o)in enumerate(R)if j>=m]
  assert rank([[r[i]for i in ids]for r in vs])==len(ids)
  result.append(len(ids))
 return result
def hidden(d):
 # At the last binary seam create exact cancellation, then carry a literal column
 # only along that zero partner, requiring a single deeper mark d levels away.
 a=[1,1];fam=[a];hist=[]
 for j in range(d):
  H=[2*j+1,2*j+4]
  E=[[1,1],[1,-1]]if j==0 else[[1,0],[1,1]]
  r=[dot(a,col)for col in zip(*E)]
  marked=[dot([h*y for h,y in zip(H,a)],col)for col in zip(*E)]
  fam=[[dot(v,col)for col in zip(*E)]for v in fam]+[marked];hist.append(r[1])
  a=r
 assert not any(hist)and a[0]and any(w[1]for w in fam);return d
if __name__=='__main__':
 rows=sum((go(l,k)for k in range(1,7)for l in range(1,k+1)),[]);assert len(rows)==56
 print('56 direct complementary-word restrictions full rank; dimensions',sorted(set(rows)), 'inherited deeper one-mark fixtures', [hidden(d)for d in range(1,7)])
