"""Independent five-singleton d² cut without reconstructing any tap from the late prefix."""
from importlib.machinery import SourceFileLoader
from pathlib import Path
from flint import fmpq_poly as Q
import os
from math import factorial,comb
R=Path(os.environ.get('RK_RESEARCH_ROOT',Path(__file__).resolve().parent.parent))
old=SourceFileLoader('fd',''.join([str(R),'/sdirk-eight-depth-seven-single-first-level/certify.py'])).load_module()
m=old.m;P=Q(old.D['d42']);g=Q([0,1]);F=lambda p:Q(p)%P
def iv(p):
 u,h,_=F(p).xgcd(P);assert u==1
 return F(h)
S=(1,2,3,4);f,h,_=m.projection(S);J=old.rowcubic()
p=old.qgcd(old.qgcd(f,h,P),J,P);assert len(p)==2;x=F(-p[0])
def nxt(i):
 r=m.covariance(S,[0],[i]);a,b,c,d=[Q(r[v]) for v in (0,1,1<<i,1+(1<<i))]
 return F(-(a+b*x)*iv(c+d*x))
cs=[g,x,F(2*x-g),nxt(2),nxt(3)]
M=[sum(((-g)**(3-j))*(40320*factorial(i)*comb(3,j)//factorial(i+j+1)) for j in range(4))for i in range(5)]
assert all(M[i]==m.stack('C'*i+'N'*3) for i in range(5))
def basis(cs,i):
 a=[Q(1)];N=Q(1)
 for k,z in enumerate(cs):
  if k==i:continue
  b=[Q(0)]*(len(a)+1)
  for j,s in enumerate(a):b[j]=F(b[j]-s*z);b[j+1]=F(b[j+1]+s)
  a=b;N=F(N*(cs[i]-z))
 return [F(t*iv(N)) for t in a]
r=[F(sum(z*w for z,w in zip(basis(cs,i),M))) for i in range(5)]
# Doubled d=2Ac-c²; first two literal values are known. Signed d moments 0..2 pay the other three without any tap.
d=[F(g*g),F(2*(g*x+(x-g)*g)-x*x)]
v=[F(a*b) for a,b in zip(r,d)]
newM=[F(-sum(vy*(cc**k) for vy,cc in zip(v,cs))) for k in range(3)]
for i in range(3):
 w=F(sum(z*u for z,u in zip(basis(cs[2:],i),newM)))
 d.append(F(w*iv(r[i+2])))
assert all(F(sum(ri*di*z**k for ri,di,z in zip(r,d,cs))).is_zero() for k in range(3))
sq=F(sum(ri*di**2 for ri,di in zip(r,d)))
assert iv(sq)*sq%P==1
for p,q in [(101,17),(103,3)]:
 def sp(v):return sum((int(a.p)%p)*pow(int(a.q)%p,-1,p)*pow(q,i,p) for i,a in enumerate(v))%p
 print(p,q,'nodes',list(map(sp,cs)),'r',list(map(sp,r)),'d',list(map(sp,d)),'sq',sp(sq))
print('univariate degree',sq.degree(),'square numerator height',max(abs(int(a)).bit_length() for a in sq.numer()),'square denominator height',int(sq.denom()).bit_length())
# Stronger certificate: no individual weight or clock difference is divided.
def product(xs):
 y=Q(1)
 for z in xs:y=F(y*z)
 return y
rr=[];ee=[]
for i,z in enumerate(cs):
 co=[Q(1)]
 for j,w in enumerate(cs):
  if j==i:continue
  coef=[Q(0)]*(len(co)+1)
  for k,e in enumerate(co):coef[k]=F(coef[k]-w*e);coef[k+1]=F(coef[k+1]+e)
  co=coef
 rr.append(F(sum(u*v for u,v in zip(co,M))))
 ee.append(product(z-w for j,w in enumerate(cs) if j!=i))
assert all(a==F(b*c)for a,b,c in zip(rr,ee,r))
I=[F((cs[1]-z)*rr[0]*d[0]+(z-cs[0])*rr[1]*d[1])for z in cs]
assert all(F((cs[1]-cs[0])*R*e)==i for R,e,i in zip(rr,d,I))
T=F(sum(a*a*product(rr[j]*ee[j] for j in range(5) if j!=i)for i,a in enumerate(I)))
assert T==F(sq*(cs[1]-cs[0])**2*product(a*b for a,b in zip(rr,ee)))
assert F(iv(T)*T)==1
print('denominator-free cardinal-square numerator',T.degree(),max(abs(int(a)).bit_length()for a in T.numer()),int(T.denom()).bit_length(),'bits')

import hashlib
packed=';'.join(map(str,T))+';'
print('original unscaled cardinal square coefficient digest',hashlib.sha256(packed.encode()).hexdigest())
