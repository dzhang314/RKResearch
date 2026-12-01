from flint import fmpq_mpoly_ctx,fmpq_poly,fmpq
from math import factorial,comb
from functools import lru_cache
R=fmpq_mpoly_ctx.get(('X','e','q','g'));Y,E,Q,G=R.gens();zp=R.constant(0);op=R.constant(1)
lam=lambda n:fmpq_poly([fmpq(comb(n,j)*(-1)**j,factorial(n+1-j)) for j in range(n+1)])
lag=-lam(7)
def lift(f):return R.from_dict({(0,0,0,i):v for i,v in enumerate(f.coeffs())})
lg=lift(lag)
def red(f):return f%lg
class A:
 def __init__(self,z):self.w=z.w if isinstance(z,A) else (red(z) if type(z)==type(Y) else R.constant(z))
 def __add__(self,y):return A(self.w+A(y).w)
 __radd__=__add__
 def __neg__(self):return A(-self.w)
 def __sub__(self,v):return self+-A(v)
 def __rsub__(self,v):return A(v)+-self
 def __mul__(self,b):return A(self.w*A(b).w)
 __rmul__=__mul__
 def __truediv__(self,b):
  b=A(b)
  if b.w.is_constant():return A(self.w/b.w.to_dict()[(0,0,0,0)])
  return self*invK(b)
 def __rtruediv__(self,b):return A(b)/self
 def __pow__(self,n):
  if n<0:return invK(self)**(-n)
  v=A(1);a=self
  while n:
   if n%2:v=v*a
   a=a*a;n//=2
  return v
 def __eq__(self,y):return self.w==A(y).w
 def ds(self):return self.w.degrees()
 def __repr__(self):return repr(self.w)
def kun(a):
 assert not any(any(z[:3]) for z in a.w.to_dict());return fmpq_poly([a.w.to_dict().get((0,0,0,i),0) for i in range(1+a.ds()[3])])
def invK(a):
 h,u,v=kun(a).xgcd(lag);assert h==1;return A(lift(u))
X,e,q,g=map(A,(Y,E,Q,G));zero=A(0);one=A(1)
def cf(f,j,i=0):return A(R.from_dict({tuple(0 if h==i else l for h,l in enumerate(exp)):w for exp,w in f.w.to_dict().items() if exp[i]==j}))
def ev(f,t,i=0):
 ans=A(0)
 for j in range(f.ds()[i],-1,-1):ans=ans*t+cf(f,j,i)
 return ans
def divmon(a,b,i=0):
 lc=cf(b,b.ds()[i],i)
 assert lc==1 or lc==-1
 x=[X,e,q,g][i];u=zero;d=b.ds()[i]
 while a!=0 and a.ds()[i]>=d:
  k=a.ds()[i];s=lc*cf(a,k,i)*x**(k-d);u=u+s;a=a-s*b
 return u,a
def I(f,j=0):return sum((cf(f,i)/(i+j+1) for i in range(f.ds()[0]+1)),zero)
def W(f):return sum((cf(f,i)*sum((X**j/(i-j) for j in range(i)),zero) for i in range(1,f.ds()[0]+1)),zero)
def ped(a,b,i):
 x=[X,e,q,g][i];m=b.ds()[i];lc=cf(b,m,i)
 while a!=0 and a.ds()[i]>=m:
  n=a.ds()[i];a=a*lc-b*cf(a,n,i)*x**(n-m)
 return a
def solve():
 assert lag.degree()==7 and [(f.degree(),m) for f,m in lag.factor()[1]]==[(7,1)] and lam(6).gcd(lag)==1
 x=1-g;z=1-2*g;t6=A(fmpq(1,2));t7=(2-g)/3;Z=(1-t7)/g
 d2=(1680*g**4-840*g**3+180*g*g-20*g+1)/4
 d1=-1680*g**4+1050*g**3-270*g*g+35*g-2
 sm=-g*d1/d2;Fa=X**2-4*g*X+2*g*g;Fo=X**2-sm*X+e;B=(X-z)**2-q;N=Fa*Fo;D=N*B*(X-t6)*(X-t7)*(X-x);B7=ev(B,t7);Bx=ev(B,x);k=2-q/(g*g)
 cons=lambda n:A(fmpq(n))
 # Input delta has coefficient one; form absolute source W(D), and the two reverse interpolants separately.
 def interp(RR):
  big,small=divmon(RR,B)
  T=k*small+B*(ev(big,x)-ev(small,x)/(g*g))
  assert ev(T,x)==ev(RR,x) and divmon(T-k*RR,B)[1]==0
  return T
 w=W(D);T0=interp(w);Tc=interp(one);Y7=(1-X)/g
 assert Tc==-(Y7-2)**2+2
 W1=5*k+4-(k+4)*Z;J=Z**3-9*Z**2+18*Z-6
 v0=W1*ev(T0,t7)-k*J*ev(w,t7);vd=W1*ev(Tc,t7)-k*J
 assert vd==4*(Z-1)*B7/(g*g) and Z!=1
 # Exact division by the monic-in-q collision factor, preserved by the physical seventh guard.
 v1,rr=divmon(v0,B7,2);assert rr==0
 delta=-v1*g*g/(4*(Z-1));assert v0+delta*vd==0 and delta.ds()[:3]==(0,1,1)
 RR=w+delta;T=T0+delta*Tc
 kd=q-2*g*g;TS,rest=divmon(T,kd,2);assert rest==0
 T=TS # k and g are source nonzero. Rescale S and rho consistently.
 H=(6-18*X/g+9*(X/g)**2-(X/g)**3)/8
 m=[I(N,j) for j in range(4)];u=[I(T*H,j) for j in range(3)]
 Md=(m[0]*m[2]-m[1]*m[1])*u[2]+(m[1]*u[1]-m[2]*u[0])*m[2]+(m[1]*u[0]-m[0]*u[1])*m[3]
 head=[divmon(f,Fa)[1] for f in (T,X*T,RR*H)];a,b,h=head
 det=cf(a,0)*cf(b,1)-cf(a,1)*cf(b,0);pn=(cf(h,0)*cf(b,1)-cf(h,1)*cf(b,0))+(cf(a,0)*cf(h,1)-cf(a,1)*cf(h,0))*X
 Wfit=det*RR*H-pn*T
 assert divmon(Wfit,Fa)[1]==0;out=divmon(Wfit,Fo)[1];A0,A1=cf(out,0),cf(out,1)
 assert Md.ds()[:3]==(0,3,0) and [p.ds()[:3] for p in (A0,A1)]==[(0,4,1),(0,4,1)]
 Re=cf(A0,0,2)*cf(A1,1,2)-cf(A0,1,2)*cf(A1,0,2)
 assert Re.ds()[:3]==(0,8,0)
 G,j=Re,Md;steps=[]
 while j!=0:
  steps.append(j.ds()[1]);G,j=j,ped(G,j,1)
 assert steps==[3,2,1,0] and G.ds()[1]==0 and kun(G).gcd(lag)==1
 print('original irreducible lambda7 diagonal, degree 7; lambda6 nonzero; singleton clocks fixed',flush=True)
 print('true delta-mask coefficient exactly 4(Y7-1)B(c7)/g^2; divided exact constant; delta bidegree (1,1), complete reciprocal k factor in interpolated T',flush=True)
 print('ordinary mixed moments exact cubic, fourth/fifth contact two bidegrees (4,1), homogeneous rear determinant degree eight; original-field pseudo-Euclid 8,3,2,1,0, nonzero unit',flush=True)
 return Md,Re,kun(G)
if __name__=='__main__':solve()
