import sys, pathlib
src=pathlib.Path(__file__).resolve().parent.parent/"dirk13-eight-plus-nine-ordered-obstruction"
sys.path.insert(0,str(src))
from calc import *
def dp(y,g,take=False):
 PP=[[],[],[],[]];QQ=[[],[],[],[]]
 def target():return [O,I]+[inter(y[:k+2],v)for k,v in enumerate(PP) if len(v)==k+2]
 def T(px):return sum((pt*w for pt,w in zip(target(),px.c)),O)
 for j in range(len(y)):
  v=y[:j+1];x=y[j];gg=g[j];aa=[]
  for i in range(j+1):
   c=card(v,i);aa.append(c.integ()(x)+gg*T(c)(x))
  for k in range(4):
   if len(PP[k])<k+2:PP[k].append((sum((r*t**(k+2)for r,t in zip(aa,v)),z)-x**(k+3)/(k+3))/gg)
   if len(QQ[k])<k+2:QQ[k].append(sum((r*h*t**k for r,h,t in zip(aa,g,v)),z)/gg)
 if take:return target(),[inter(y[:k+2],v)for k,v in enumerate(QQ) if len(v)==k+2]
 S=hull(y);q=inter(y,g);K0=T(S);A=certdiv(S.integ()+q*K0,S);LL=[];DD=[];kk=[]
 for m,h in enumerate(QQ):
  if len(h)<m+2:break
  k,f=divmod(q*Y**m,S);L=inter(y[:m+2],h)-T(f);E=certdiv(f.integ()-q*L,S);LL.append(L);DD.append(E);kk.append(k)
 U=[];C=[]
 for m in range(1,len(LL)):
  U.append(K0*kk[m]-LL[m]+Y**m*LL[0]);C.append(Y**m*DD[0]-A*kk[m]-DD[m])
 return S,q,K0,A-LL[0],DD[0],U,C
