"""K=Q(q), exact two-anchor Hankel, head calibration and forbidden common roots."""
from flint import fmpq,fmpq_poly as Q,nmod_poly as P
from math import factorial,comb
from functools import reduce
from hashlib import sha256
D=[9088,33280,-890624,87808,10756480,-23126432,18823840,-6588344,823543];d8=Q(D);Xq=Q([0,1])
class K:
 def __init__(self,a=0):self.v=a.v if isinstance(a,K)else (a if isinstance(a,Q)else Q([a]))%d8
 def __add__(self,a):return K(self.v+K(a).v)
 __radd__=__add__
 def __neg__(self):return K(-self.v)
 def __sub__(self,b):return self+-K(b)
 def __rsub__(self,b):return K(b)+(-self)
 def __mul__(self,b):return K(self.v*K(b).v)
 __rmul__=__mul__
 def iv(self):
  g,a,_=self.v.xgcd(d8);assert g==Q([1]);return K(a)
 def __truediv__(self,b):return self*K(b).iv()
 def __pow__(self,n):
  r=K(1);v=self
  while n:
   if n%2:r=r*v
   v=v*v;n//=2
  return r
 def __bool__(self):return not self.v.is_zero()
 def __eq__(self,b):return self.v==K(b).v
def trim(f):
 while f and not f[-1]:f.pop()
 return f
def add(f,g):return trim([(f[i]if i<len(f)else K())+(g[i]if i<len(g)else K())for i in range(max(len(f),len(g)))])
def sc(f,a):return trim([b*a for b in f])
def mul(f,g):
 h=[K()for _ in range(max(len(f)+len(g)-1,0))]
 for i,x in enumerate(f):
  for j,y in enumerate(g):h[i+j]+=x*y
 return trim(h)
def ev(f,x):return reduce(lambda v,a:v*x+a,reversed(f),K())
def div(f,g):
 f=f[:];h=[K()for i in range(max(len(f)-len(g)+1,0))];iv=g[-1].iv()
 while len(f)>=len(g):
  k=len(f)-len(g);c=f[-1]*iv;h[k]=c
  for j,v in enumerate(g):f[k+j]-=c*v
  trim(f)
 return h,f
def gcd(f,g):
 while g:f,g=g,div(f,g)[1]
 return sc(f,f[-1].iv())
def interp(fn,ds):
 p=[]
 for i in range(ds+1):
  g=[K(1)];v=fn(K(i))
  for j in range(ds+1):
   if i!=j:g=mul(g,[K(-j),K(1)]);v=v/K(i-j)
  p=add(p,sc(g,v))
 assert all(ev(p,K(i))==fn(K(i))for i in range(ds+1,ds+3));return p
def exact():
 q=K(Xq);t=2*q;c=3*q;I=7*q;T=I+2;one=[K(1)]
 lag=lambda n:[K(sum(fmpq(comb(n,j)*comb(j,k)*(-1)**(n-j),factorial(j))for j in range(k,n+1)))for k in range(n+1)];L=lag(3);base=mul([K(-1),K(-2),K(1)],[-t,K(1)])
 mu=lambda n,f:sum((v*sum((K(fmpq(comb(n,i)*comb(j,k)*(-1)**(n-i+j-k)*factorial(k),factorial(i+k+1)))*T**(i+k)for i in range(n+1)for k in range(j+1)),K())for j,v in enumerate(f)),K())
 for v in(t,c,I,T,I-t,I-c,I**2-2*I-1,ev(L,t),ev(L,I),mu(7,one),ev(base,c)):assert v*v.iv()==1
 G=[K(-1),K(-2),K(1)];assert div(L,G)[1]==[K(),K(fmpq(-2,3))]
 anchorbase=mul([-c,K(1)],L);slope=mu(3,anchorbase);a=mu(3,[K()]+anchorbase)/slope
 head=interp(lambda z:ev(base,c)*(c-z)*mu(7,one)-mu(4,mul(base,[-z,K(1)]))*ev(L,c),1)
 def hank(h):
  f=mul([-a,K(1)],[-h,K(1)]);A,B,C,E,F=[mu(2,[K()]*i+f)for i in range(5)]
  return A*(C*F-E*E)-B*(B*F-C*E)+C*(B*E-C*C)
 H=interp(hank,3);assert len(head)==2 and len(H)==4
 for v in(ev(head,I),ev(H,c),ev(H,I)):assert v*v.iv()==1
 assert gcd(head,L)==gcd(H,L)==one
 return a,slope,head,H,L,I,c
def run(verbose=True):
 a,slo,A,H,L,I,c=exact();out=[];sha=sha256()
 for f in([a,slo],A,H,L):
  for v in f:sha.update((str(v.v)+'\n').encode())
 if verbose:print('original field Q[q]/D8: exact partner, slope, Fc equality, two-anchor Hankel and cubic L3 coefficient digest',sha.hexdigest())
 for p,q in((191,138),(233,35)):
  d=P(D,p);assert d.degree()==8 and d(q)==0 and d.derivative()(q)
  def place(v):
   o=0
   for i,b in enumerate(v.v):
    n,t=int(b.p),int(b.q);assert t%p;o+=n*pow(t,-1,p)*pow(q,i,p)
   return o%p
  aa,st=place(a),place(slo);g,h,l=[P([place(v)for v in f],p)for f in(A,H,L)]
  assert st and (g.degree(),h.degree(),l.degree())==(1,3,3);pairs=[]
  for f in(g,h):
   e,b,k=f.xgcd(l);assert e.is_one()and f*b+l*k==e;pairs.append([list(map(int,g0))for g0 in (f,l,b,k)])
  vals=(int(g(place(I))),int(h(place(c))),int(h(place(I))))
  assert all(vals);out.append((p,pairs))
  if verbose:print('complete place',p,q,'true slope, partner',st,aa,'F_c−L3 numerator, Hankel coefficients',list(map(int,g)),list(map(int,h)),'head(I),H(c),H(I)',vals,'two original coprimality checks')
 return out
if __name__=='__main__':run()
