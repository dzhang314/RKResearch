"""Two-way height-two feeds, both nonzero and silent true signed seeds. These are local controls, not order-nine tableaux."""
from fractions import Fraction as F
def dot(x,y):return sum((a*b for a,b in zip(x,y)),F(0))
def det(x):
 a=[r[:]for r in x];z=F(1)
 for i in range(len(a)):
  j=next((j for j in range(i,len(a))if a[j][i]),None)
  if j is None:return F(0)
  if i!=j:a[i],a[j]=a[j],a[i];z=-z
  y=a[i][i];z*=y
  for b in a[i+1:]:
   d=b[i]/y
   for k in range(i+1,len(a)):b[k]-=d*a[i][k]
 return z
def one(signed,flip):
 # True heights 0|12|34|5|67|89|10,11|12. Differentially vary both second taps and both second seed entries.
 q=F(1);h=list(map(F,[0,-1,3,1,5,3,4,7,5,9,6,8,7]));x,y=h[3:5]
 if flip:h[3],h[4]=y,x;x,y=y,x
 v=list(map(F,[2,5,-7,0,3,0,-1,4,0,1,0,2,0]))if signed else [F(1)]*13;w=[F(1)]*13 if signed else [F(0)]*12+[F(3)]
 S=[[F(0)]*13 for _ in range(13)];u,uu=h[1:3]
 for i in (1,2):S[i][0]=v[i]*h[i]/v[0]
 for i,Y in zip((3,4),(F(7),F(-3))):
  a=Y*(h[i]/2-uu)/(u-uu);b=Y-a;S[i][1]=a/(u*v[1]);S[i][2]=b/(uu*v[2])
 c=h[5];K=F(11);a=K*(2*q-y)/(x-y);b=K-a;S[5][3]=a/7;S[5][4]=b/(-3);assert S[5][3]*S[5][4]
 S[5][1]=F(2);S[5][2]=F(-1)
 for i,js in[(6,[5]),(7,[5]),(8,[6,7]),(9,[6,7]),(10,[8,9]),(11,[8,9]),(12,[10,11])]:
  for j in js:S[i][j]=F(i+j+1)
 for i in range(3,13):S[i][0]=(v[i]*h[i]-dot(S[i],v))/v[0]
 def op(z):return [dot(r,z)for r in S]
 def diag(z):return [a*b for a,b in zip(h,z)]
 def hops(j,z):
  for _ in range(j):z=op(z)
  return z
 def row(j):
  a=w
  for _ in range(j):a=[dot(r,a)for r in zip(*S)]
  return a
 assert op(v)==diag(v);Y=hops(2,v);F3=op(Y);rr=row(4);R5=row(5);lam=dot(row(7),v);assert Y[3:5]==[7,-3]and F3[5]==11 and rr[5]*F3[5]==lam and lam
 assert dot(R5,diag(Y))==2*q*lam and all(R5[j]==rr[5]*S[5][j]for j in(3,4))
 cols=[v,diag(v),diag(diag(v)),Y,diag(Y),F3];assert det(list(map(list,zip(*(a[:6]for a in cols)))))==v[0]*v[1]*v[2]*u*uu*(uu-u)*Y[3]*Y[4]*(y-x)*F3[5]!=0
 ng=op(op(diag(Y)));gn=diag(op(op(Y)));nx=op(diag(op(Y)));G=[a-2*b+c for a,b,c in zip(ng,nx,gn)];assert not any(G[:6]) and G[6:8]==[S[i][5]*F3[5]*(h[i]-4*q)for i in (6,7)] and G[7]!=0
 return [int(det(list(map(list,zip(*(a[:6]for a in cols)))))),int(G[7])]
if __name__=='__main__':
 for signed in(False,True):print('literal orientation','signed'if signed else 'ordinary','six-prefix determinant and nonzero fourth contrast',[one(signed,fl)for fl in(False,True)])
