"""Alternative quotient algebra, direct chronological fourth taps, and the original reflected Legendre fit."""
from literal import du
from fields import F,FK,openfield,image,coord,staged,outer,division
from functools import reduce
class Algebra:
 def __init__(self,K,s,r):
  self.K=K;self.P=FK(K);self.h=self.P([r,-s,1])
 def __call__(self,v):
  if isinstance(v,Elem):return v
  q=self.P([v if hasattr(v,'to_list')else self.K(v)]);return Elem(self,q)
 def gen(self):return Elem(self,self.P([0,1]))
class Elem:
 def __init__(self,K,f):self.K=K;self.f=f%K.h
 def __add__(self,x):return Elem(self.K,self.f+self.K(x).f)
 __radd__=__add__
 def __sub__(self,x):return Elem(self.K,self.f-self.K(x).f)
 def __rsub__(self,x):return self.K(x)-self
 def __neg__(self):return Elem(self.K,-self.f)
 def __mul__(self,x):return Elem(self.K,self.f*self.K(x).f)
 __rmul__=__mul__
 def __pow__(self,i):return Elem(self.K,pow(self.f,i,self.K.h))if i>=0 else self.inv()**(-i)
 def inv(self):
  one,a,_=self.f.xgcd(self.K.h);assert one.is_one();return Elem(self.K,a)
 def __truediv__(self,x):return self*self.K(x).inv()
 def __rtruediv__(self,x):return self.inv()*self.K(x)
 def norm(self):
  q=(self.f*self.K.gen().f)%self.K.h;return self.f[0]*q[1]-self.f[1]*q[0]
 def is_zero(self):return self.f.is_zero()
def fit(g,s,x,rev):
 o=s.K(0);one=s.K(1);h=x-one;be=1+2*s-s*s;k=4*s-be*(2-s);tap=2*s*(3*s-2)/k;t=[o,s,2*s];nt=[o,o,s*tap];y=[one+v for v in t];d=[one+2*w-w*w+2*a for w,a in zip(t,nt)]
 A=[[one]*3,[2*w*w-a-h*w for w,a in zip(t,nt)],[h*w-be*a/2 for w,a in zip(t,d)]]
 rhs=[h,o,-h*(one/2+h-h*h/2)];det=du.lit.old.det;den=det(A);nt3=[]
 for i in range(3):
  mat=[[b if j==i else r[j]for j in range(3)]for b,r in zip(rhs,A)];nt3.append(det(mat)/den)
 for a,b in zip(A,rhs):assert(sum((c*n for c,n in zip(a,nt3)),o)-b).is_zero()
 z=one+2*h-h*h+2*sum((w*a for w,a in zip(nt3,t)),o);leg=lambda y:70*y**4-140*y**3+90*y*y-20*y+1
 def lag(X,a):return sum((a[i]*(X-y[(i+1)%3])*(X-y[(i+2)%3])/((y[i]-y[(i+1)%3])*(y[i]-y[(i+2)%3]))for i in range(3)),o)
 vals=[leg(g*w)/a for w,a in zip(y,d)];B=(leg(g*x)-z*lag(x,vals))/(z*(z-lag(x,d)));assert not B.norm().is_zero()
 return B,lambda c:lag((1-c if rev else c)/g,vals)-B*lag((1-c if rev else c)/g,d)
def run(E,S,M,W,rec):
 p=rec['p'];ex=F(rec['d'],p);aa,bb=[outer(M,w,p)for w in W];x=F([0,1],p);d=division(aa,x**618*(6*x-1)).gcd(division(bb,6*x-1));assert d==ex and d.gcd(d.derivative()).is_one()
 s0,r0,receipt=[F(rec[k],p)for k in('s','r','w')];M1=[staged(v,False)for v in (M,*W)];P1=[staged(v,True)for v in [*E,S]]
 num=0
 for phi,m in d.factor()[1]:
  assert m==1;K=openfield(phi,p);Kx=FK(K);g=coord(K,phi,p);ev=lambda vals:image(K,phi,p,vals);sig=ev(list(s0));pi=ev(list(r0))
  # Check both root values individually in all original equations and force uniqueness by xgcd independently of which equation is first.
  mw=[Kx([ev(f.get(i,[0]))for i in range(max(f)+1)])for f in M1];assert [q.degree()for q in mw]==[28,144,126]and all(q(sig).is_zero()for q in mw);u=mw[-1]
  for w in mw[-2::-1]:one,a,b=u.xgcd(w);assert one==a*u+b*w;u=one
  assert u.degree()==1
  pol=[]
  for f in P1:
   ls=[]
   for j in range(max(i for _,i in f)+1):
    coeffs=[ev(f.get((i,j),[0]))for i in range(max(i for i,_ in f)+1)];ls.append(Kx(coeffs)(sig))
   pol.append(Kx(ls))
  assert [q.degree()for q in pol]==[5,5,6,6,18]and all(q(pi).is_zero()for q in pol);u=pol[-1]
  for w in pol[-2::-1]:one,a,b=u.xgcd(w);assert one==a*u+b*w;u=one
  assert u.degree()==1
  R=Algebra(K,sig,pi);u=R.gen();v=R(sig)-u;gg=R(g);assert not (u-v).norm().is_zero()
  co=du.lit.old.qco(gg,u,v);a=co[1]/co[0];h=co[2]/co[0];assert (co[3]/co[0]-a*h).is_zero()
  bf,af=fit(gg,u,a/gg,False);br,ar=fit(gg,v,h/gg,True);bs=[(bf*ar(t)**2-br*af(t)**2).norm()for t in(0,1,-1,2,3)];assert all(not y.is_zero()for y in bs)and bs[0]==ev(list(receipt))
  num+=phi.degree()
 assert num==1871;print(p,'both moment-based quartic reconstructions, actual fourth row three-tap solves, all ordered quadratic-root units and five sparse coefficient probes on all 1871 gamma residues matched',flush=True)
