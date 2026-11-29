"""Exact first-eligible obstruction for the 5-reverse truthful lexical architecture."""
from itertools import product
from functools import cache
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'erk12-twenty-two-real-lobatto'))
from build22 import *
X=[Z,(O-J/33)/2,(O-H/33)/2,K(1,2),(O+H/33)/2,(O+J/33)/2,O]
Y=[O-z for z in X]
nonmid=(1,2,4,5)
# Grade six plus nonunary grade seven is full on the eligible sites after the release.
A,D,_=fchart();P=phi(A)
rr=[pad(minus([Z]*6+[K(7,fac(t))],[dt(row,P(t))for row in D]),7)for t in trees(7)if len(t)!=1]
rr += [pad(minus([Z]*5+[K(6,fac(t))],[dt(row,P(t))for row in D]),7)for t in trees(6)]
assert len(span(rr))==4 and all(not ev(f,Z) and not ev(f,O) and not ev(f,K(1,2))for f in rr)
def I(p,t):return ev(intp(p),t)
@cache
def R5(ai,bi,ri):
 a,b,r=Y[ai],Y[bi],Y[ri]
 c=[Z,a,b]
 num=[nodal(y for y in c if y!=x)for x in c]
 w=[integral(f)/ev(f,x)for x,f in zip(c,num)]
 if not w[2]:return None
 p=1/(6*a*w[2])
 R=[[],[a],[b-p,p],w];c=c+[O]; ac=[dt(row,c)for row in R]
 W=[[O]*4,c,[x*x for x in c],ac]
 if len(span(W))!=4:return None
 R.append([v[0]for v in solve(W,[[r],[r*r/2],[r**3/3],[r**3/6]])])
 c=c+[r]
 DD=solve([point(x,3)for x in (Z,O,r)],[e(k,5)for k in (0,3,4)])
 S=[([O]*5,[O])]
 for i in range(3):
  for d,f in S:
   assert not any(minus(pad(f,3),[dt(row,d)for row in DD]))
  S=[rr for d,f in S for rr in [([dt(row,d)for row in R],intp(f)),([x*y for x,y in zip(c,d)],[Z]+f)]]
 # Last word is C^3. All rooted word differences below have exactly zero nominal size-three polynomial.
 assert S[-1][1]==[Z]*3+[O]
 def Dec(d):return [dt(row,d)for row in DD]
 for d,f in S:
  assert d[0]==ev(f,Z) and d[3]==ev(f,O) and d[4]==ev(f,r)
 W3=nodal([Z,O,r])
 V4=minus(mul([O,-O],S[-1][1]),Dec([x*(O-y)for x,y in zip(S[-1][0],c)]))
 Z4=[Dec([dt(row,minus(d,scale(S[-1][0],p[3]))) for row in R])for d,p in S]
 assert all(not ev(f,Z)for f in Z4)
 return span([pad(z,5)for z in [W3,V4]+Z4])
passed=[]
from collections import Counter
CT=Counter()
for ia,ib,ri in product(range(6),range(6),range(1,6)):
 if ia==ib:continue
 W=R5(ia,ib,ri)
 if W is None:CT['singular']+=1;continue
 CT['rank'+str(len(W))]+=1
 for af in nonmid:
  gates=[[ev(p,Y[af])for p in W],[ev(p,K(1,2))for p in W]]
  l=len(span(gates))
  for j in set(range(1,6))-{3,af}:
   if len(span(gates+[[I(p,Y[j])for p in W]]))<=l:passed.append((ia,ib,ri,af,j))
assert CT=={'rank3':150} and not passed
CT['passed']=len(passed)
print('finite exact 5-stage discrepancy ranks',CT)
print('all first eligible compatibility survivors',passed[:40])
