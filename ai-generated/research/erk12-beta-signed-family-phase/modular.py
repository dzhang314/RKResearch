"""Independent actual tree replay over a denominator-safe simple splitting place."""
from circuit import *
from pathlib import Path
from itertools import combinations
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'erk12-beta-thirteen-paid-dormant'))
from head13 import oldhead, head, catalog, TT,T3,T4, tree, basis, solve, ae,size
PR=0
class M:
 __slots__=("n",)
 def __init__(self,a=0):
  if isinstance(a,M):self.n=a.n;return
  a=Q(a);d=a.denominator%PR
  if not d:raise ZeroDivisionError
  self.n=(a.numerator*pow(d,-1,PR))%PR
 def __add__(self,v):return M((self.n+M(v).n)%PR)
 __radd__=__add__
 def __neg__(self):return M((-self.n)%PR)
 def __sub__(self,v):return M((self.n-M(v).n)%PR)
 def __rsub__(self,v):return M(v)-self
 def __mul__(self,v):return M((self.n*M(v).n)%PR)
 __rmul__=__mul__
 def __truediv__(self,v):
  d=M(v).n
  if not d:raise ZeroDivisionError
  return M(self.n*pow(d,-1,PR)%PR)
 def __rtruediv__(self,v):return M(v)/self
 def __pow__(self,n):return M(pow(self.n,n,PR))
 def __eq__(self,v):return self.n==M(v).n
 def __bool__(self):return bool(self.n)
class Field:
 def __init__(self):self.zero=M(0);self.one=M(1)
def qr(a,b):
 r=M(a*a-4*b).n
 if not r:raise ArithmeticError
 t=M(pow(r,(PR+1)//4,PR))
 if t*t!=r:raise ArithmeticError
 roots=[(a-t)/2,(a+t)/2]
 return sorted(roots,key=lambda x:x.n)
def design(pr,r):
 global PR
 PR=pr
 return exact_design(list(map(M,r)),qr)
def split(p):
 global PR
 PR=p
 P=[M(a).n for a in T5]
 d=s.Poly.from_list(P[::-1],X,modulus=p)
 fac=d.factor_list()[1]
 if len(fac)!=5 or any(f.degree()!=1 or n!=1 for f,n in fac):return []
 return sorted(int(-f.TC()*pow(int(f.LC()),-1,p))%p for f,n in fac)
def find():
 for pr in s.primerange(1009,20000):
  if pr%4!=3:continue
  try:r=split(pr)
  except (ZeroDivisionError,ValueError):continue
  if not r:continue
  for Pidx in combinations(range(5),3):
   ri=[None]*5
   for a,b in zip(REST,Pidx,strict=True):ri[a]=r[b]
   ri[2],ri[4]=[q for j,q in enumerate(r)if j not in Pidx]
   try:
    T=design(pr,ri)
    clock=T["ord"]+[M(0),M(S),M(ri[2]),M(ri[4])]+[M(ri[i])for i in REST]
    if len({M(u).n for u in clock})!=len(clock):continue
    if not ev(T["h"],T["z"]) or T["x"]==M(E/2):continue
    return pr,ri
   except (ValueError,ZeroDivisionError,ArithmeticError):pass
 raise RuntimeError("no guarded place")

def literal(B):
 H=Field();z,o=H.zero,H.one
 P=B["P"];e,x,y,ss,zz=map(M,[E,B["x"],B["y"],S,B["z"]])
 trial=[B["roots"][j]for j in REST]
 base=oldhead(s.Rational(E.numerator,E.denominator))
 AA=[[M(q)for q in row]for row in base]
 proper=[M(a)for a in head(s.Rational(E.numerator,E.denominator))[6][:5]]
 F=tree(AA,TT,H)
 def sol(new,A,F,tt):
  return solve([F[t]for t in tt],[new(t)for t in tt],H)
 def scalar(t,r):return r**size(t)/size(t)
 AA.append(sol(lambda t:scalar(t,x),AA,F,T3))
 F=tree(AA,TT,H)
 L4={}
 for t in T4:
  ee=(ae(AA[7],F,t,H)-scalar(t,e))/ev(P,e)
  xx=(ae(AA[8],F,t,H)-scalar(t,x))/ev(P,x)
  a=(xx-ee)/(x-e);L4[t]=[ee-e*a,a]
 AA.append(sol(lambda t:scalar(t,y)+ev(P,y)*ev(L4[t],y),AA,F,T4))
 F=tree(AA,TT,H)
 alpha={t:ae(proper,F,t,H)-scalar(t,e)for t in TT}
 assert all(not alpha[t]for t in T4)
 proj=lambda t,r:alpha[t]*ev(J,r)/ev(J,e)
 C=trial+[e,x,y]
 Q5={}
 for t in TT:
  W=[proj(t,r)for r in trial]+[ae(AA[i],F,t,H)-scalar(t,r)for i,r in zip((7,8,9),(e,x,y),strict=True)]
  Q5[t]=solve([[r**j for j in range(6)]for r in C],W,H)
 for t in T4:
  assert Q5[t]==pad(mul(P,L4[t]),6)
 AA.append(sol(lambda t:scalar(t,ss)+proj(t,ss),AA,F,TT))
 F=tree(AA,TT,H)
 AA.append(sol(lambda t:scalar(t,zz)+ev(Q5[t],zz),AA,F,TT))
 F=tree(AA,TT,H)
 assert len(basis(list(F.values()),[z]*len(TT),H))==10
 r=B["roots"];O=B["ord"]
 c=[O[4],r[2],O[5],r[4],O[6],O[7],O[8]]
 for i,u in enumerate(c,12):
  S0=(i in (13,15))
  AA.append(sol(lambda t:scalar(t,u)+(proj(t,u)if S0 else ev(Q5[t],u)),AA,F,TT)+[z]*(i-12))
 assert len(AA)==19 and all(len(row)==i for i,row in enumerate(AA))
 actual=[sum(q,z)for q in AA]
 N=nod(O)
 ordmass=lambda c:atnode(N,c,B["psie"])
 qe=M(atnode(N7,E,nu));qs=M(atnode(N7,S,nu))
 p=[M(Q0),z,z,z,qe,-qe/3,qe/3,ordmass(e),ordmass(x),ordmass(y),qs,ordmass(zz)]
 for i,u in enumerate(c,12):
  p.append(atnode(N7,u,nu)if i in (13,15)else ordmass(u))
 assert len(set(v.n for v in [actual[0],actual[7]]+actual[8:]))==13
 assert all(p[i]for i in [0]+list(range(4,19)))
 for j in range(11):assert sum((w*u**j for w,u in zip(p,actual,strict=True)),z)==o/(j+1)/(j+2)
 T=catalog(11);F=tree(AA,T,H)
 n=0;bad=[]
 for t in T:
  q=sum((w*v for w,v in zip(p,F[t],strict=True)),z)-o/size(t)/(size(t)+1)
  if all(size(u)<=5 for u in t):
   assert not q,(t,q.n)
   n+=1
  if q and size(t)==7:bad.append((t,q.n))
 assert n==572 and bad
 print('Independent literal modular place:',PR,'; exact flat conditions:',n,'; earliest nonflat example:',bad[0])
if __name__=="__main__":
 if len(sys.argv)==1:
  p,r=find()
 else:p=int(sys.argv[1]);r=list(map(int,sys.argv[2:]))
 print('Virtual split prime and oriented algebraic-coordinate residues:',p,r,flush=True)
 literal(design(p,r))
