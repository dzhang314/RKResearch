import sys,json
from pathlib import Path
from fractions import Fraction as Q
import sympy as S
from flint import arb as R,arb_mat as M,ctx
from math import prod
ctx.dps=120
HERE=Path(__file__).resolve().parent
pack=HERE.parent
sys.path.insert(0,str(pack/'dirk13-eight-plus-nine-real12'))
from actual import replay
data=json.loads((HERE/'live12-roots.json').read_text());X=S.symbols('X');L=R(data['L']);q0=list(map(R,data['density_ascending']));po=S.Poly.from_list([S.Rational(t)for t in reversed(data['density_ascending'])],X)
root=[]
for (a,b),m in po.intervals(eps=S.Rational(1,10**100)):
 assert m==1 and a>0 and b<1
 lo,hi=R(str(a)),R(str(b));root.append((lo+hi)/2+R(0,((hi-lo)/2).upper()))
assert len(root)==5
def pc(roots):
 c=[R(1)]
 for t in roots:c=[(c[j-1]if j else 0)-(t*c[j]if j<len(c)else 0)for j in range(len(c)+1)]
 return c
def val(c,x):
 v=R(0)
 for u in reversed(c):v=u+v*x
 return v
def ip(xs,ys,t):return sum(v*prod((t-b)/(a-b)for j,b in enumerate(xs)if i!=j)for i,(a,v)in enumerate(zip(xs,ys)))
def solve(A,b):return list(M(A).solve(M([[v]for v in b])))
def make():
 y=[R(t)for t in data['early_y']]+[L*v for v in root[:3]]
 oldlabels=[R(1),root[3],root[4]];c=[v/L for v in y]+oldlabels
 H=[sum(q/(k+1)for k,q in enumerate(pc(c[:i]+c[i+1:])))for i in range(12)]
 w=[h/prod(c[i]-v for j,v in enumerate(c)if i!=j)for i,h in enumerate(H)]
 assert all(0 not in v for v in w)
 g=[v*H[1]/(6*h)for v,h in zip(y,H[:9])]
 assert all(0 in g[i]-R(t)for i,t in enumerate(data['early_g']))
 ww=w[:9];gg=[w1*t for w1,t in zip(ww,g)]
 ks=[0,1,2,3,0,4,1,5,2];kind=[0,0,0,0,1,0,1,0,1];deg=[0,0,0,1,1,2,2,3,3]
 F=[[v**k*(vv if f else 1)for v,vv in zip(y,g)]for k,f in zip(ks,kind)]
 N=[[R(0)]*9 for _ in range(9)];pp={k:[]for k in range(3,9)}
 for j in range(1,9):
  x=y[j];gj=g[j];t=[x,x*x/2,x**3/3+gj]
  for k in range(3,9):
   a=deg[k]+1
   if len(pp[k])<a:break
   t.append((0 if kind[k]else x**(ks[k]+1)/(ks[k]+1))+gj*ip(y[1:a+1],pp[k],x))
  ii=[0,1,2,3,5,7][:j+1]if j<=5 else [0,1,2,3,4,5,6];m=len(ii)
  row=solve([F[i][:m]for i in ii],[t[i]for i in ii]);a=row+[R(0)]*(9-m)
  for i in range(j+1):N[i][j]=ww[j]*a[i]/(ww[i]*L)
  for k in range(3,9):
   if len(pp[k])<deg[k]+1:pp[k].append((sum(v*d for v,d in zip(a,F[k]))-(0 if kind[k]else x**(ks[k]+1)/(ks[k]+1)))/gj)
  for k in [k for k in range(min(len(t),7))if k not in ii]:
   assert 0 in sum(v*d for v,d in zip(a,F[k]))-t[k]
 a,b=1-root[3],1-root[4];xx=[1-y0/L for y0 in y];Bs=[t*(t-a)*(t-b)for t in xx];sig=[2*bb*(3*t*t-2*(a+b)*t+a*b)for t,bb in zip(xx,Bs)]
 for i,row in enumerate(N):row[8]+=(Bs[i]**2-sum(j*k for j,k in zip(row,sig)))/sig[8]
 # Seven reverse adjoints survive the last physical column correction by positivity-free scalar IBP.
 for j in range(9):
  f1=[L*sum(ww[i]*N[i][j]*F[k][i]for i in range(9))/ww[j]for k in range(7)]
  xi=y[j];g0=g[j];target=[xi,xi**2/2,xi**3/3+g0]+[(0 if kind[k]else xi**(ks[k]+1)/(ks[k]+1))+g0*ip(y[1:deg[k]+2],pp[k],xi)for k in range(3,7)]
  assert all(0 in v-q for v,q in zip(f1,target))
 old=json.loads((pack/'dirk13-two-free-copy-eight-bank/generic-eight.json').read_text())
 rat=b/a
 def cv(v):
  p,q=v;return val(list(map(R,p)),rat)/val(list(map(R,q)),rat)
 A0=[[a*cv(v)for v in row]for row in old['A']];D0=[[cv(v)/a**j for v in row]for j,row in enumerate(old['D'])];c0=[a*cv(v)for v in old['c']]
 N=[list(reversed(row))for row in reversed(N)];xx.reverse();ww=list(reversed(ww))
 E=[[t**k for k in range(6)]for t in xx];J=[[t**(k+1)/(k+1)for k in range(6)]for t in xx]
 A=[row+[R(0)]*9 for row in A0]
 for i,row in enumerate(N):
  v=[q-sum(n*h[k]for n,h in zip(row,E))for k,q in enumerate(J[i])]
  A.append([sum(v[k]*D0[k][j]for k in range(6))for j in range(8)]+row)
 W=[w[9],R(0),R(0),R(0),R(0),w[10],R(0),w[11]]+ww
 assert sum(0 not in v for v in W)==12 and all(A[i][j]==0 for i in range(17)for j in range(i+1,17))
 assert all(0 in sum(row)-v for row,v in zip(A,c0+xx))
 print('twelve nonzero physical weights; old origin and two copies:',*[v.str(9)for v in w[9:]],'old a,b',a.str(10),b.str(10),'all seven adjoints and literal stage sums checked',flush=True)
 return A,W,c0+xx
if __name__=='__main__':replay(*make())
