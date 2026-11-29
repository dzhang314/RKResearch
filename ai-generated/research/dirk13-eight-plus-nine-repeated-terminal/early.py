from calc import *

def expose(y,g):
 PP=[[],[],[]];QQ=[[],[],[]]
 def target():return [O,O,I]+[inter(y[1:k+3],v)for k,v in enumerate(PP)if len(v)==k+2]
 def T(f):
  t=target();assert len(t)>=len(f.c);return sum((w*v for w,v in zip(t,f.c)),O)
 for j in range(1,len(y)):
  v=y[:j+1];x=y[j];gg=g[j];aa=[]
  for i in range(j+1):
   c=card(v,i);aa.append(c.integ()(x)+gg*T(c)(x))
  for k in range(3):
   if len(PP[k])<k+2:PP[k].append((sum((a*t**(k+3)for a,t in zip(aa,v)),z)-x**(k+4)/(k+4))/gg)
   if len(QQ[k])<k+2:QQ[k].append(sum((a*h*t**k for a,h,t in zip(aa,g,v)),z)/gg)
 S=hull(y);q=inter(y,g); K=T(S);Ls=[]
 for m,l in enumerate(QQ):
  if len(l)<m+2:break
  _,p=divmod(Y**m*q,S);L=inter(y[1:m+3],l)-T(p);Ls.append(L)
 return K,Ls
