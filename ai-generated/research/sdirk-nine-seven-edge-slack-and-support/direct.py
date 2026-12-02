"""Independent literal path multiplication on all 21 compatible height shapes.
These are test graphs with actual row-sum clocks, not order-nine witnesses."""
from fractions import Fraction as F
from itertools import combinations
def build(k,jj):
 l=7-jj;vertices=[]
 for j in range(8):
  vertices.append((j,7-j,False))
  if 0<j<7 and j!=k:vertices.append((j,6-j if l<=j<k else 7-j,l<=j<k))
 n=len(vertices);assert n==13;N=[[F()for _ in range(n)]for _ in range(n)];g=-3
 for i,(f,r,off)in enumerate(vertices[1:],1):
  taps=[j for j,(h,s,_)in enumerate(vertices[:i])if h<f and s>r];assert taps
  shift=10+i if off else f
  w=[1+(i+3*j)%5 for j in taps]
  for j,v in zip(taps,w):N[i][j]=F(shift*v,sum(w))
 c=[g+sum(row)for row in N];b=[F(1 if i==n-1 else ((3*i+2)%5)-2)for i in range(n)]
 fs=[];rs=[-1]*n
 for i in range(n):fs.append(max([0]+[fs[j]+1 for j in range(i)if N[i][j]]))
 for i in reversed(range(n)):rs[i]=max(([0]if b[i]else [])+[rs[j]+1 for j in range(i+1,n)if N[j][i]])
 assert fs==[v[0]for v in vertices] and rs==[v[1]for v in vertices]
 off={j:i for i,(j,r,flag)in enumerate(vertices)if flag}
 def powcol(v,n):
  for _ in range(n):v=[sum(t*x for t,x in zip(row,v))for row in N]
  return v
 def powrow(v,n):
  for _ in range(n):v=[sum(t*x for t,x in zip(col,v))for col in zip(*N)]
  return v
 ntests=0
 for p in range(l,k):
  for q in range(p,k):
   total=F()
   for path in combinations(range(n),7):
    w=b[path[-1]]*(c[path[p]]-(g+p))*(c[path[q]]-(g+q+1))
    for i,j in zip(path,path[1:]):w*=N[j][i]
    total+=w
   a,z=off[p],off[q];pred=powcol([F(1)]*n,p)[a];succ=powrow(b,6-q)[z]
   contracted=(c[a]-(g+p))*(c[z]-(g+q+1))*pred*succ
   for i in range(p,q):contracted*=N[off[i+1]][off[i]]
   assert total==contracted and total;ntests+=1
 return ntests
if __name__=='__main__':
 n=sum(build(k,jj)for k in range(1,7)for jj in range(1,7)if k+jj>=7)
 print('21 explicit 13-by-13 row-sum graph fixtures: all original half-path maxima and',n,'nonzero full-ordinal off-block factorizations match')
