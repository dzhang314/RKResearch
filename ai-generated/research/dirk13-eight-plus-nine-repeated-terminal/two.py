from calc import *
import sys

def dp(y,g):
 t=y[2];gt=g[2];PP=[[t+1],[t**2+t+1],[t**3+t**2+t+1]];QQ=[[(gt-o/6)/(t-1)],[(t*gt-o/6)/(t-1)]]
 def target():return [O,O,I]+[inter(y[:k+2],v)for k,v in enumerate(PP)if len(v)==k+2]
 def T(f):
  tar=target();assert len(tar)>=len(f.c);return sum((w*v for w,v in zip(tar,f.c)),O)
 for j in range(1,len(y)):
  v=y[:j+1];x=y[j];gg=g[j];aa=[]
  for i in range(j+1):
   c=card(v,i);aa.append(c.integ()(x)+gg*T(c)(x))
  def dot(a,b):return sum((x*y for x,y in zip(a,b)),z)
  for k in range(3):
   a=(dot(aa,[t**(k+3) for t in v])-x**(k+4)/(k+4))/gg
   if len(PP[k])<k+2:PP[k].append(a)
   else:assert inter(y[:k+2],PP[k])(x)==a
  for k in range(2):
   a=dot(aa,[h*t**(k+1)for t,h in zip(v,g)])/gg
   if len(QQ[k])<k+3:QQ[k].append(a)
   else:assert inter(y[:k+3],QQ[k])(x)==a
 S=hull(y);pp=inter(y,g);K=T(S);E=certdiv(S.integ()+pp*K,S);L=[];M=[];ks=[]
 for m,h in enumerate(QQ,1):
  if len(h)<m+2:break
  k,f=divmod(pp*Y**m,S);ll=inter(y[:m+2],h)-T(f);mm=certdiv(f.integ()-pp*ll,S);L.append(ll);M.append(mm);ks.append(k)
 q=K*Y;l=E*Y+K*ks[0]-L[0];r=E*ks[0]+M[0];uu=cc=None
 if len(L)>1:
  k=ks[1]-Y*ks[0];uu=K*k-L[1]+Y*L[0];cc=Y*M[0]-M[1]-E*k
 spec=None
 if len(target())>len(S.c):
  b=T(Y*S)-Y*K;v=-certdiv((Y*S).integ()-Y*S.integ()+pp*b,S);spec=b,v
 return S,pp,q,l,r,uu,cc,spec
