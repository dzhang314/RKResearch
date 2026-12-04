from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'dirk14-seven-row-four-rough-forward-inlet-rigidity'))
# Generic forward high interpolation identity over Q(x,z)[F] / (A F^2 + B F + C)
from sevengatesfinal import K,one,zero,r,x,z,ys,ffx,ffy,ga,gb,g0,f1
S=-gb/(ga*f1);TT=-(g0/f1)/(ga*f1)
class E:
 __slots__=('a','b')
 def __init__(w,a=0,b=0):
  if isinstance(a,E):w.a=a.a;w.b=a.b
  else:w.a=K(a);w.b=K(b)
 def __neg__(a):return E(-a.a,-a.b)
 def __add__(a,b):b=E(b);return E(a.a+b.a,a.b+b.b)
 __radd__=__add__
 def __sub__(a,b):return a+(-E(b))
 def __rsub__(a,b):return E(b)-a
 def __mul__(a,b):
  b=E(b);d=a.b*b.b;return E(a.a*b.a+d*TT,a.a*b.b+a.b*b.a+d*S)
 __rmul__=__mul__
 def inv(a):
  a0=a.a+a.b*S;de=a.a*a0-a.b**2*TT;return E(a0/de,-a.b/de)
 def __truediv__(a,b):return a*E(b).inv()
 def __rtruediv__(a,b):return a.inv()*b
 def __pow__(a,n):
  w=E(1)
  for j in range(n):w=w*a
  return w
 def van(a):return a.a.n.is_zero()and a.b.n.is_zero()
def ev(p,t):
 a=E(0)
 for z in reversed(p):a=a*t+z
 return a
def add(p,q,k):return [(p[i]if i<len(p)else E(0))+((q[i]*k)if i<len(q)else E(0))for i in range(max(len(p),len(q)))]
def mul(p,q):
 a=[E(0)]*(len(p)+len(q)-1)
 for j,t in enumerate(p):
  for i,u in enumerate(q):a[i+j]=a[i+j]+t*u
 return a
def hull(s):
 p=[E(1)]
 for t in s:p=mul(p,[-t,E(1)])
 return p
def prim(p):return [E(0)]+[z/(j+1)for j,z in enumerate(p)]
def quo(p,q):
 a=p.copy();g=[E(0)]*(max(0,len(p)+1-len(q)));assert (q[-1]-1).van()
 for k in range(len(g)-1,-1,-1):
  t=a[k+len(q)-1];g[k]=t
  for j,d in enumerate(q):a[k+j]=a[k+j]-t*d
 assert all(d.van()for d in a)
 return g
ts=[E(i)for i in(one,x,ys,z)];vs=[E(q)for q in(one,ffx,ffy)]+[E(0,1)];G=hull(ts);CAR=[]
for j,t in enumerate(ts):
 u=hull(ts[:j]+ts[j+1:]);a=ev(u,t);CAR.append([v/a for v in u])
def interp(v):
 p=[E(0)]*4
 for t,u in zip(v,CAR):p=add(p,u,t)
 return p
I=interp(vs);A0=add([I[0]*v for v in G],I,-G[0]);JA=prim(A0);L=interp([ev(JA,t)/f for t,f in zip(ts,vs)]);assert all(t.van()for t in L[2:]);L=L[:2];JXG=prim([E(0)]+G);R2=interp([ev(JXG,t)/f for t,f in zip(ts,vs)]);print('old-four affine identity proved',flush=True)
def verify(lam):
 T=add(I,G,E(lam));T0=T[0];JXT=prim([E(0)]+T);R1=interp([ev(JXT,t)/f for t,f in zip(ts,vs)])
 k=quo(add(JA,mul(T,L),-1),G);assert len(k)==2
 U=quo(add(JXG,mul(T,R2),-1),G);V=quo(add(JXT,mul(T,R1),-1),G)
 # Numerator of the fifth divided-difference determinant, multiplied by T(0).
 H=add([t*T0 for t in U],[E(0)]+k,-1);N=add([v*R1[3]for v in H],[v*R2[3]*T0 for v in V],-1)
 assert all(t.van()for t in N[3:]);assert not k[1].van()
 err1=N[1]*k[1]-2*N[2]*k[0];err2=N[0]*k[1]**2-N[2]*k[0]**2
 return err1.van(),err2.van()
if __name__=='__main__':
 for i in range(6):
  result=verify(i);assert result==(True,True);print('mark polynomial parameter',i,'both coefficient identities',result,flush=True)
