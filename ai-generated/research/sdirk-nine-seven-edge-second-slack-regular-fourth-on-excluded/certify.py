"""Exact K=Q(q)[z]/cubic, then the full monic quadratic extension algebra; no modular reduction."""
import json
from pathlib import Path
from flint import fmpq_poly as Q,fmpq as Rat
from functools import reduce
from math import comb,factorial
from hashlib import sha256
prev=Path(__file__).resolve().parent.parent/'sdirk-nine-seven-edge-ordinary-second-slack-regular-candidates'
data=json.loads((prev/'candidate-data.json').read_text());N=Q(data['norm'])
def pol(v):return Q([Rat(s)for s in v])
kd=Q(data['D']);QQ=Q([0,1]);qr=lambda v:v%kd
mod=[pol(row)%kd for row in data['cubic']];unit=lambda v:v.xgcd(kd)[1];assert mod[-1].gcd(kd)==Q([1]);mod=[qr(v*unit(mod[-1]))for v in mod]
def kt(a):
 while a and not a[-1]:a.pop()
 return a
def kp(a,b):
 c=[Q([])]*max(0,len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):c[i+j]=(c[i+j]+x*y)%kd
 return kt(c)
def ka(a,b):return kt([((a[i] if i<len(a)else Q([]))+(b[i]if i<len(b)else Q([])))%kd for i in range(max(len(a),len(b)))])
def ks(a,x):return kt([(v*x)%kd for v in a])
def kv(a,b):
 a=a[:];out=[Q([])]*max(0,len(a)-len(b)+1);v=unit(b[-1]);assert (v*b[-1])%kd==Q([1])
 while len(a)>=len(b):
  i=len(a)-len(b);t=(v*a[-1])%kd;out[i]=t
  for j,w in enumerate(b):a[i+j]=(a[i+j]-t*w)%kd
  kt(a)
 return kt(out),a
class K:
 __slots__=('v',)
 def __init__(self,v=0):self.v=v.v if isinstance(v,K)else(kv(kt(v[:]),mod)[1] if isinstance(v,list) and len(v)>=4 else kt(v[:]) if isinstance(v,list) else kt([qr(v if isinstance(v,Q)else Q([v]))]))
 def __add__(self,b):return K(ka(self.v,K(b).v))
 __radd__=__add__
 def __neg__(self):return K([-v for v in self.v])
 def __sub__(self,b):return self+-K(b)
 def __rsub__(self,b):return K(b)+(-self)
 def __mul__(self,b):return K(kp(self.v,K(b).v))
 __rmul__=__mul__
 def __pow__(self,n):
  r=K(1);u=self
  while n:
   if n%2:r=r*u
   u=u*u;n//=2
  return r
 def inv(self):
  a,b=mod[:],self.v[:];u,v=[],[Q([1])]
  while b:
   d,r=kv(a,b);a,b=b,r;u,v=v,ka(u,[-x for x in kp(d,v)])
  assert len(a)==1;w=K(ks(u,unit(a[0])));assert w*self==K(1);return w
 def __truediv__(self,b):return self*K(b).inv()
 def __bool__(self):return bool(self.v)
 def __eq__(self,b):return self.v==K(b).v
 def __repr__(self):return str(self.v)
Z=K([Q([]),Q([1])]);I=K(1);O=K(0)
def cut(a):
 while a and not a[-1]:a.pop()
 return a
def plus(a,b):return cut([(a[i]if i<len(a)else O)+(b[i]if i<len(b)else O)for i in range(max(len(a),len(b)))])
def sc(a,h):return cut([h*v for v in a])
def prod(a,b):
 out=[O]*max(0,len(a)+len(b)-1)
 for i,u in enumerate(a):
  for j,v in enumerate(b):out[i+j]=out[i+j]+u*v
 return cut(out)
def div(a,b):
 a=a[:];u=[O]*max(0,len(a)-len(b)+1);ib=b[-1].inv()
 while len(a)>=len(b):
  j=len(a)-len(b);v=a[-1]*ib;u[j]=v
  for i,w in enumerate(b):a[i+j]=a[i+j]-v*w
  cut(a)
 return cut(u),a
def gcd(a,b):
 while b:a,b=b,div(a,b)[1]
 return sc(a,a[-1].inv())
def hp(a,t):return reduce(lambda z,c:z*t+c,reversed(a),O)
def msolve(M,R):
 n=len(M);a=[list(s)+list(b)for s,b in zip(M,R)];inds=[]
 for j in range(n):
  k=next(i for i in range(j,n)if a[i][j]);a[k],a[j]=a[j],a[k];inds.append(k)
  s=a[j][j].inv();a[j]=[s*v for v in a[j]]
  for k in range(n):
   if k!=j:
    s=a[k][j];a[k]=[r-s*v for r,v in zip(a[k],a[j])]
 return [c[n:]for c in a],inds
def digest(xs):
 return sha256(repr([[str(v)for v in x.v]for x in xs]).encode()).hexdigest()
def main():
 # Retrieve q from the original bivariate support, not a floating approximation.
 q=K(QQ);assert not hp([K(x)for x in data['D']],q)
 at=lambda arr:hp([hp([K(Rat(c))for c in row],q)for row in arr],Z)
 assert not at(data['cubic']);m=-at(data['shape_const'])/at(data['shape_m']);t=2*q;B=1+m;T=7*q+2;h3=3*q;h4=4*q
 d0=I/2;d1=B/2;Yt=2*t*(t*t-2*t+m)/((5+m)*t-4*B);delta=(1+2*t-t*t)/2+Yt
 def mu(n,k):
  return sum((K(Rat((-1)**(k-i+n-j)*comb(k,i)*comb(n,j)*factorial(i),factorial(i+j+1)))*T**(i+j)for i in range(k+1)for j in range(n+1)),O)
 ds=[d0,d1,d1,delta,delta];S=[[I,O],[O,I]]
 for i in range(5):S.append([2*u-m*v for u,v in zip(S[-1],S[-2])])
 def front(i,j=0):return [a*b**j for a,b in zip([I if not i else O,*S[i],t**i,Z**i],ds)]
 K7=[front(i)+[h3**i,O]for i in range(5)]+[front(i,1)+[O,h3**i]for i in range(2)]
 rr,_=msolve(K7,[[mu(4,i)]for i in range(5)]+[[O],[O]])
 w=[a[0]for a in rr];assert w[5];d3=w[6]/w[5]
 modes=[(i,0)for i in range(5)]+[(i,1)for i in range(3)]+[(0,2)]
 mat=[front(i,j)+[h3**i*d3**j,O if j else mu(3,i+1)-h4*mu(3,i)]for i,j in modes]
 J7=[[(I if i==j else O)for j in range(7)]for i in range(7)]
 ix,piv=msolve(mat[:7],J7)
 def summed(aa,bb):return sum((a*b for a,b in zip(aa,bb)),O)
 # Coefficients on first seven feature coordinates (1,...,x^4,y,xy).
 hlin=[-sum((s[j0]*v for s,v in zip(ix,mat[7])),O)for j0 in range(7)]
 vlin=[-sum((s[j0]*v for s,v in zip(ix,mat[8])),O)for j0 in range(7)]
 a=cut(hlin[5:]+[I]);b=cut(hlin[:5]);c=cut(vlin[:5]);l=cut(vlin[5:])
 assert gcd(a,b)==[I];P=plus(plus(prod(b,b),sc(prod(prod(a,b),l),-I)),prod(prod(a,a),c))
 E=prod(prod(prod(prod([O,I],[m,K(-2),I]),[-t,I]),[-Z,I]),[-h3,I])
 dE=[K(i)*u for i,u in enumerate(E)][1:];assert len(E)==7 and gcd(E,dE)==[I]
 f,rem=div(P,E);assert not rem and len(f)==3;f=sc(f,f[-1].inv());assert gcd(f,E)==[I] and gcd(f,a)==[I]
 print('original previous degree=8 times 3; linear incidence inverse pivots',piv)
 print('degree-eight complete incidence, divisor degrees',len(P)-1,len(E)-1,len(f)-1,'quadratic coefficients',digest(f))
 class X:
  __slots__=('v',)
  def __init__(self,v=0):self.v=v.v if isinstance(v,X)else (div(v,f)[1]if isinstance(v,list)else cut([K(v)]))
  def __add__(self,b):return X(plus(self.v,X(b).v))
  __radd__=__add__
  def __neg__(self):return X(sc(self.v,-I))
  def __sub__(self,b):return self+-X(b)
  def __rsub__(self,b):return X(b)+(-self)
  def __mul__(self,b):return X(prod(self.v,X(b).v))
  __rmul__=__mul__
  def __eq__(self,b):return self.v==X(b).v
  def __pow__(self,n):
   r=X(1)
   for _ in range(n):r=r*self
   return r
  def inv(self):
   v=self.v+[O,O];A,Bb=v[0:2];n=A*A-f[1]*A*Bb+f[0]*Bb*Bb
   r=X([(A-f[1]*Bb)/n,-Bb/n]);assert r*self==X(1);return r
  def __truediv__(self,b):return self*X(b).inv()
 x=X([O,I]);y=-X(b)/X(a);cs9=[x**i*y**j for i,j in modes]
 co=[sum((X(t0)*h0 for t0,h0 in zip(row,cs9)),X(0))for row in ix]
 assert all(sum((X(c0)*t0 for c0,t0 in zip(row,co)),X(0))==u for row,u in zip(mat,cs9))
 wt=[-v/co[6] for v in co[:6]]+[co[6].inv()]
 m4=h4*h4-2*h4+m;assert m4 and h4 and h4!=t and h4!=Z and h4!=h3
 S0=(wt[1]*X(2-h4)-wt[2])/X(m4);S1=wt[1]+X(h4)*S0
 entries=[(wt[0]/X(-h4),X(d0)),(S0,X(d1)),(wt[3]/X(t-h4),X(delta)),(wt[4]/X(Z-h4),X(delta)),(wt[5]/X(h3-h4),X(d3)),(wt[6]/(x-X(h4)),y)]
 assert S1-X(h4)*S0==wt[1]and X(2-h4)*S1-X(m)*S0==wt[2]
 w4=X(mu(3,0))-sum((v for v,_ in entries),X(0));A1=sum((v*d for v,d in entries),X(0));A2=sum((v*d*d for v,d in entries),X(0))
 square=A1*A1+w4*A2;si=square.inv();assert square*si==X(1)
 print('all original quotient units and seven modified readings checked; undivided on4 square',digest(square.v),'inverse',digest(si.v))
if __name__=='__main__':main()
