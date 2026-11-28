from hidden_core import *
G=gammas(V)
ALL=(1<<(p*p))-1
def point(x,y):return (x%p)*p+y%p
def directions(rows):
 t=None
 for u,v in rows:
  if u or v:
   if t is None:t=(u,v)
   elif (u*t[1]-v*t[0])%p:return 2,None
 return (0,None)if t is None else (1,t)
def data(y,R,row,zz,cur):
 yy=[z**4%p for z in y];vv=[r[-1]for r in R]
 b,k=row
 E=((dot(b,yy)-zz**5*I(5))%p,dot(b,vv))
 KK=[(dot(r,yy),dot(r,vv))for r in k]
 return cur,E,KK

def cut(mask,y,info):
 S=[v for v,u in pool(W[y],tuple(row[0]for row in info))if not u]
 if not S:return 0
 n,h=directions(d for _,_,K in info for d in K)
 if n==2:return mask
 H=0;f=I(G[y])
 for ss in S:
  a,b=(f*sum(w*n[1][i]for w,n in zip(ss,info))%p for i in (0,1))
  if not n:H|=1<<point(a,b)
  else:
   c,d=h
   for k in range(p):H|=1<<point(a+k*c,b+k*d)
 return mask&H
