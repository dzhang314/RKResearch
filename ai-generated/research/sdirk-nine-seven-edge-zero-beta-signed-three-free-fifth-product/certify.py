"""Original Q(z) field. Recover q by the genuine linear gcd, integrate and interpolate bounded polynomials."""
import json
from pathlib import Path
from flint import fmpq_poly as Q,fmpq as Rat
from functools import reduce
from math import comb,factorial
from hashlib import sha256
prev=Path(__file__).resolve().parent.parent/'sdirk-nine-seven-edge-zero-beta-signed-three-cubic-heads'
data=json.loads((prev/'candidate-data.json').read_text());N=Q(data['norm'])
def pol(v):return Q([Rat(s)for s in v])
class K:
 __slots__=('v',)
 def __init__(self,v=0):self.v=v.v if isinstance(v,K)else ((v if isinstance(v,Q)else Q([v]))%N)
 def __add__(self,b):return K(self.v+K(b).v)
 __radd__=__add__
 def __neg__(self):return K(-self.v)
 def __sub__(self,b):return self+-K(b)
 def __rsub__(self,b):return K(b)+(-self)
 def __mul__(self,b):return K(self.v*K(b).v)
 __rmul__=__mul__
 def __pow__(self,n):
  r=K(1);u=self
  while n:
   if n%2:r=r*u
   u=u*u;n//=2
  return r
 def inv(self):
  d,s,_=self.v.xgcd(N);assert d==Q([1]);return K(s)
 def __truediv__(self,b):return self*K(b).inv()
 def __bool__(self):return not self.v.is_zero()
 def __eq__(self,b):return self.v==K(b).v
 def __repr__(self):return str(self.v)
Z=K(Q([0,1]));I=K(1);O=K(0)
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
from functools import lru_cache
def setup():
 mono=[hp([K(Rat(r[j]))if j<len(r)else O for r in data['cubic']],Z)for j in range(max(map(len,data['cubic'])))];gq=gcd([K(x)for x in data['D']],mono);assert len(gq)==2;q=-gq[0];T=7*q+2;t=2*q;c=3*q;a=4*q;x=q+2*Z-2
 @lru_cache(None)
 def mu(n,k):return sum((K(Rat((-1)**(k-i+n-j)*comb(k,i)*comb(n,j)*factorial(i),factorial(i+j+1)))*T**(i+j)for i in range(k+1)for j in range(n+1)),O)
 def fit(n,f):return sum((u*mu(n,j)for j,u in enumerate(f)),O)
 def lag(n):return [K(sum(Rat(comb(n,i)*(-1)**(n-i)*comb(i,j),factorial(i))for i in range(j,n+1)))for j in range(n+1)]
 L3,L4=lag(3),lag(4);X=[O,I];G=[-I,K(-2),I];U=prod(prod(G,[-t,I]),[-Z,I]);lam=mu(7,0);r4c=fit(4,U)/hp(U,c);Fc=lam/r4c
 nu=lambda h,w:fit(3,prod(prod(L3,[-h,I]),[-w,I]))
 wc=nu(x,a)/((c-x)*(c-a)*Fc);V=prod(U,[-x,I]);wa=(fit(3,V)-wc*hp(V,c))/hp(V,a)
 V=prod(U,[-a,I]);wx=(fit(3,V)-wc*hp(V,c))/hp(V,x);Fx=nu(c,a)/((x-c)*(x-a)*wx)
 Fa=nu(c,x)/((a-c)*(a-x)*wa);Ga=lam/wa
 hs=[t,Z,c,x,a];f3=[O,O,Fc,Fx,Fa];f4=[O,O,O,O,Ga]
 # ordinary true columns; replace actual u,v by the two remainder-coefficient rows mod X²−2X−1
 E=[[I,O,O,O,O,O,O,O,I/2]];rem=[div([O]*j+[I],G)[1]+[O,O]for j in range(5)]
 E +=[[v[j]for v in rem]+[O,O,O,O]for j in (0,1)]
 E +=[[v**j for j in range(5)]+[r,v*r,g,O]for v,r,g in zip(hs,f3,f4)]
 em=[[O]*j+[I]for j in range(5)]+[L3,prod(X,L3),L4,[]]
 I8=[[I if i==j else O for j in range(8)]for i in range(8)]
 A,pivs=msolve([row[1:]for row in E],I8)
 def weights(pol):return [sum((fit(2,prod(pol,em[i+1]))*A[i][j]for i in range(8)),O)for j in range(8)]
 ker=[I]+[-sum((r[i]*E[i][0]for i in range(8)),O)for r in A]
 prof=reduce(plus,(sc(f,c)for f,c in zip(em,ker)),[])
 kk=[fit(2,prod([O]*j+[I],prof))for j in range(3)]
 assert not kk[0] and kk[1];sig=kk[2]/kk[1]
 rr0=weights([O,-sig,I]);rr1=weights([I]);assert not rr0[0] and not rr1[0]
 factors=([I,K(2)-sig],hs)
 moments=[mu(2,j)for j in range(3)]+[fit(2,L3),fit(2,prod(X,L3)),fit(2,prod(L3,L3))]
 def ev(pi):
  pc=I+pi;ps=K(2)-sig;pdet=pc*pc+2*pc*ps-ps*ps
  den=[h*h-sig*h+pi for h in hs];num=[b+c*pi for b,c in zip(rr0,rr1)]
  S0=(num[1]*(pc+2*ps)-num[2]*ps)/pdet;S1=(num[2]*pc-num[1]*ps)/pdet;S2=2*S1+S0
  ww=[n/d for n,d in zip(num[3:],den)]
  GP=[[I]*5,hs,[h*h for h in hs],f3,[h*f for h,f in zip(hs,f3)],[f*f for f in f3]]
  m0,m1,m2,n0,n1,sq=[v-w-sum((rr*g for rr,g in zip(ww,gp)),O)for v,w,gp in zip(moments,[S0,S1,S2,O,O,O],GP)]
  gram=(m0*m2-m1*m1)*sq-m2*n0*n0+2*m1*n0*n1-m0*n1*n1
  return gram*reduce(lambda a,b:a*b,den,pdet)
 outs=[ev(K(i))for i in range(8)];C=[]
 for i,y in enumerate(outs):
  f=[y]
  for j in range(8):
   if j!=i:f=sc(prod(f,[K(-j),I]),K(Rat(1,i-j)))
  C=plus(C,f)
 assert len(C)==4;print('original σ constant (zero π slope), exact seven-denominator Gram numerator degree',len(C)-1,'absolute coefficient digest',digest(C),flush=True)
 lj=lag(5);l0=fit(2,lj);l1=fit(2,prod(X,lj));jj=plus(sc(lj,kk[1]),sc(prod([l1-sig*l0,l0],prof),-I))
 m1=[fit(1,prod([O]*j+[I],jj))for j in range(3)];assert not m1[0] and m1[1];sig6=m1[2]/m1[1];print('exact original terminal-pair calibration μ1(J)=0, μ1(HJ) unit; sixth sum digest',digest([sig6]),flush=True)
 assert hp(C,K(11))==ev(K(11))
 import sys
 conv=lambda a:[str(t)for t in a.v]
 obj={'q':conv(q),'sigma5':conv(sig),'sigma6':conv(sig6),'k1':conv(kk[1]),'j1':conv(m1[1]),'product_cubic':[conv(v)for v in C]}
 out=json.dumps(obj,indent=2,sort_keys=True)+'\n';doc=Path(__file__).with_name('original-field.json')
 if '--emit' in sys.argv:doc.write_text(out)
 else:assert doc.read_text()==out
 print('independent exact ninth parameter-11 equality; raw leading nonzero, full absolute field coordinates reproducible')
 return q,sig,C,sig6
if __name__=='__main__':setup()
