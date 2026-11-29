from pathlib import Path
import sys
from math import isqrt,factorial as fac
from fractions import Fraction as Fr
import json
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'erk11-seventeen-fixed-ancestry'))
import exact as e
K=e; cr=[e.dot(row,[e.O]*len(row))for row in e.A]; ids=[6,7,8,10]; xi=[cr[i]for i in ids]
def prod(v,start):
 for t in v:start*=t
 return start
def feprod(v):
 q=e.O
 for x in v:q=e.mul(q,x)
 return q
D0=[]
for j in ids:
 c=cr[j];d=e.add(e.mul(e.rat(5),e.dot(e.A[j],[feprod([v]*4)for v in cr])),e.neg(feprod([c]*5)))
 D0.append(e.mul(d,feprod([e.add(c,e.neg(cr[i]))for i in ids if i!=j])))
DD=[e.mul(v,e.inv(D0[0]))for v in D0]
def poly(roots,one):
 r=[one]
 for y in roots:r=[-y*r[0]]+[r[k-1]-y*r[k]for k in range(1,len(r))]+[r[-1]]
 return r
def vals(z,fx,cst):
 a,s,p=z;cs=[fx(v)*a for v in xi];Ds=[fx(v)for v in DD];one=cst(1);zero=cst(0);out=[]
 for j in (0,1,3):
  x=cs[j];rs=[zero,one]+[y for i,y in enumerate(cs)if i!=j];base=poly(rs,one);W=[p,-s,one]
  low=[sum((u*v for h,u in enumerate(base)for k,v in enumerate(W)if h+k==i),zero)for i in range(8)]
  N=[sum((v*cst(fac(i),fac(i+k+1))for i,v in enumerate(low)),zero)for k in (2,3)]
  den=x*(x-one)*prod([x-y for i,y in enumerate(cs)if j!=i],one)*(x*x-s*x+p);out.append([*N,den])
 x,y,z=out;f=[Ds[0]*x[0]*y[2]-Ds[1]*y[0]*x[2],Ds[0]*x[1]*y[2]-Ds[1]*y[1]*x[2],x[0]*z[1]-x[1]*z[0]]
 return f,out
def convert(q,rad,cst):
 return sum((cst(z)*w for z,w in zip(q[0],rad)),cst(0))/cst(q[1])
def rad(r,s,t):return [1,r,s,r*s,t,r*t,s*t,r*s*t]
def high():
 import mpmath as mp
 m=mp.mpf;mp.mp.dps=130;rs=rad(mp.sqrt(3),mp.sqrt(7),mp.sqrt(147+42*mp.sqrt(7)));cs=lambda n,d=1:m(n)/d;fx=lambda q:convert(q,rs,cs)
 F=lambda a,s,p:tuple(vals([a,s,p],fx,cs)[0]);t,u=map(m,['.396526529','.701545611']);pt=mp.findroot(F,(m('1.130418882'),t+u,t*u),maxsteps=20,tol=m('1e-115'));J=mp.jacobian(F,pt);return list(pt),J**-1
B=320;U=1<<B
class I:
 def __init__(self,lo,hi=None):self.lo=lo;self.hi=lo if hi is None else hi
 def __add__(x,y):
  if not isinstance(y,I):return NotImplemented
  return I(x.lo+y.lo,x.hi+y.hi)
 __radd__=__add__
 def __neg__(x):return I(-x.hi,-x.lo)
 def __sub__(x,y):return x+-y
 def __mul__(x,y):
  if not isinstance(y,I):return NotImplemented
  q=[a*b for a in (x.lo,x.hi)for b in (y.lo,y.hi)];return I(min(q)//U,-((-max(q))//U))
 __rmul__=__mul__
 def __truediv__(x,y):
  assert y.hi<0 or y.lo>0
  return x*I((U*U)//y.hi,-((-U*U)//y.lo))
 def mag(x):return max(abs(x.lo),abs(x.hi))
def cst(n,d=1):assert d>0;return I(n*U//d,-((-n*U)//d))
def sq(x):assert x.lo>0;return I(isqrt(x.lo*U),isqrt(x.hi*U)+1)
class J:
 def __init__(self,x,d):self.x=x;self.d=d
 @classmethod
 def const(cls,x):return J(x,[cst(0)]*3)
 def __add__(x,y):
  if not isinstance(y,J):y=J.const(y)
  return J(x.x+y.x,[a+b for a,b in zip(x.d,y.d)])
 __radd__=__add__
 def __neg__(x):return J(-x.x,[-v for v in x.d])
 def __sub__(x,y):return x+-y
 def __rsub__(x,y):return -x+y
 def __mul__(x,y):
  if not isinstance(y,J):y=J.const(y)
  return J(x.x*y.x,[a*y.x+b*x.x for a,b in zip(x.d,y.d)])
 __rmul__=__mul__
def dot(row,v):return sum((x*y for x,y in zip(row,v)),cst(0))
def run():
 st=json.loads(Path(__file__).with_name('newton-data.json').read_text());assert st['precision']==B and st['radius_exponent']==125;M=[[I(w)for w in row]for row in st['inverse']];center=[I(v)for v in st['center']];radius=U>>125;box=[I(v.lo-radius,v.hi+radius)for v in center]
 rs=rad(sq(cst(3)),sq(cst(7)),sq(cst(147)+cst(42)*sq(cst(7))));rs[0]=cst(1);fx=lambda q:convert(q,rs,cst)
 base=vals(center,fx,cst)[0];Jv,out=vals([J(x,[cst(int(i==j))for j in range(3)])for i,x in enumerate(box)],fx,cst)
 off=max(dot(row,base).mag()for row in M);Q=max(sum((cst(int(i==j))-dot(row,[v.d[j]for v in Jv])).mag()for j in range(3))for i,row in enumerate(M))
 assert off<radius//(1<<75) and Q<U//(1<<75)
 a,s,p=box;t=(s-sq(s*s-cst(4)*p))/cst(2);u=(s+sq(s*s-cst(4)*p))/cst(2);out=vals(box,fx,cst)[1];q=[v[0]/v[2]for v in out];r=[v[1]/v[2]for v in out];ds=[fx(DD[i])for i in (0,1,3)]
 kap=(r[0]*ds[0])/(r[2]*ds[2]);sites=[cst(0)]+[a*fx(q)for q in xi]+[t,u,cst(1)]
 assert all((x-y).lo>U//500 or (y-x).lo>U//500 for i,x in enumerate(sites)for y in sites[:i])
 assert all(x.lo>U//1000 or x.hi<-U//1000 for x in q+r+[kap])
 guards=[(a,1130,1131),(t,396,397),(u,701,702),(kap,-478,-477)]
 for y,l,h in guards:assert y.lo*1000>l*U and y.hi*1000<h*U
 print('Dyadic interval Newton: dimension 3, radius 2^-125, both scaled center error and derivative row-sum < 2^-75.')
 print('Physical brackets: 1.130<a<1.131, .396<t<.397, .701<u<.702, -.478<kappa<-.477; eight-node separation >1/500.')
 print('Six singleton second/third-Beta cardinal weights have absolute value >1/1000. Both barycentric singleton relations at 7,8,11 pass exactly at the common real root.')
 return center,box,fx
if __name__=='__main__':run()
