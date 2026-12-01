"""Reconstruct the original boundary cubic, both K[T] quintics and a complete good-place polynomial unit."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from math import factorial
from flint import nmod_poly as NP
import json,os
R=Path(__file__).resolve().parent
K=SourceFileLoader('prefix',str(R.parent/'sdirk-eight-depth-seven-no-singleton-first/certify.py')).load_module()
F=K.F;g=K.g;gi=K.inv(g);c,ns,ps,d,_=K.run()
zero=F(0);one=F(1)
def trim(a):
 a=list(a)
 while a and a[-1]==0:a.pop()
 return a
def add(a,b):return trim([F((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)) for i in range(max(len(a),len(b)))])
def scale(a,s):return trim([F(v*s) for v in a])
def mul(a,b):
 if not a or not b:return []
 z=[F(0)]*(len(a)+len(b)-1)
 for i,v in enumerate(a):
  for j,w in enumerate(b):z[i+j]+=v*w
 return trim(list(map(F,z)))
def ev(a,x):
 y=zero
 for h in reversed(a):y=F(y*x+h)
 return y
def prod(z):
 y=[one]
 for u in z:y=mul(y,u)
 return y
def mon(a):return scale(a,K.inv(a[-1])) if a else []
def quo(a,b):
 z=trim(a);v=[zero]*max(0,len(z)-len(b)+1);k=K.inv(b[-1])
 while len(z)>=len(b):
  i=len(z)-len(b);v[i]=F(z[-1]*k);z=add(z,[zero]*i+scale(b,-v[i]))
 return trim(v),z
def gcd(a,b):
 a,b=mon(a),mon(b)
 while b:a,b=b,mon(quo(a,b)[1])
 return a
def solve(A,r):
 n=len(r);M=[list(x)+[v] for x,v in zip(A,r)]
 for i in range(n):
  j=next(j for j in range(i,n) if M[j][i]!=0);M[i],M[j]=M[j],M[i];v=K.inv(M[i][i]);M[i]=[F(x*v) for x in M[i]]
  for j in range(n):
   if j!=i:v=M[j][i];M[j]=[F(x-v*y) for x,y in zip(M[j],M[i])]
 return [z[-1] for z in M]
nd=[F(sum((a*b for a,b in zip(row,d)),zero)) for row in ns]
C=[[one]*5,c,[F(x*x) for x in c],[F(x**3) for x in c],d,nd]
v=solve(list(map(list,zip(*C[:5]))),[-x for x in nd])+[one]
assert all(F(sum((a*b for a,b in zip(row,v)),zero)).is_zero() for row in zip(*C))
phi=v[:4]
h=[-one,gi];P=add(add(mul(h,h),scale(h,-2)),[-one])
def integ(poly,j):return F(sum((a*factorial(i)*factorial(j)/factorial(i+j+1) for i,a in enumerate(poly)),zero))
def pair(poly):return F(sum((a*integ(poly,j) for j,a in enumerate(phi)),zero))
r0,r1,r2=[pair(poly) for poly in [P,mul(h,P),mul(mul(h,h),P)]]
assert r0.is_zero() and not r1.is_zero()
S=F(r2*K.inv(r1));assert K.fld(S)=='5f3e02f3939f46df68e0f1edb6090942effd5e3b5ae2df0a2e50ddd3b3a605e9'
print('original five-row signed cubic kernel unit, moments zero/live, exact degree-41 height-two pair sum')
h=[-one,gi];P=add(add(mul(h,h),scale(h,-2)),[-one]);ell=scale(add(scale(h,4),scale(mul(add(h,[F(-4)]),P),-1)),F(1)/4);l2=mul(ell,ell)
def integ(poly,j):return F(sum((a*factorial(i)*factorial(j)/factorial(i+j+1) for i,a in enumerate(poly)),zero))
H=[F((one-s)*gi-one) for s in c];V=[F(a*gi**3/40320) for a in ps[-1]];assert all(v!=0 for v in V)
def u(t):return mul(P,add(add(mul(h,h),scale(h,-S)),[F(t)]))
M0=solve(C[:5],[integ(u(0),j) for j in range(4)]+[zero]);M1=solve(C[:5],[integ(P,j) for j in range(4)]+[zero]);m=[[a,b] for a,b in zip(M0,M1)];U=[[ev(u(0),F(1-z)),ev(P,F(1-z))] for z in c]
ac=[F(4*integ(poly,0)+12*sum((v*x**k*ev(ell,1-y) for v,x,y in zip(V,H,c)),zero)) for k,poly in enumerate([l2,mul(l2,h)])]
def polys():
 mprod=prod(m);fs=[]
 for k,con in enumerate(ac):
  z=scale(mprod,con)
  for i in range(5):z=add(z,scale(mul(U[i],prod(m[:i]+m[i+1:])),F(9*V[i]**2*H[i]**k)))
  fs.append(z)
 return fs
Fs=polys();assert [len(z)-1 for z in Fs]==[5,5]
assert all(not z.is_zero() for z in H+V+[U[i][1] for i in range(5)]) and all(not ps[j][j].is_zero() for j in range(5))
print('both true original degree-five numerator equations with no affine or physical pole cancellation')
def place(p,g0):
 def sp(f):
  z=0
  for a in reversed(f):z=(g0*z+int(a.p)*pow(int(a.q)%p,-1,p))%p
  return z
 T=NP([int(x)%p for x in K.old.D['d42']],p);assert T.degree()==42 and int(T(g0))==0 and int(T.derivative()(g0))!=0
 fn=[NP([sp(v) for v in r],p) for r in Fs];q,a,b=fn[0].xgcd(fn[1]);assert all(z.degree()==5 for z in fn)
 def vv(r):return [sp(x) for x in r]
 def fw(s):return list(map(int,s))
 data=dict(p=p,g=g0,cl=vv(c),h=vv(H),rho=vv(v),mom=vv([r0,r1,r2]),S=sp(S),nu=vv(V),U=list(map(vv,U)),m=list(map(vv,m)),A=vv(ac),F=list(map(fw,fn)),gcd=fw(q),left=fw(a),right=fw(b));assert q==a*fn[0]+b*fn[1]
 return data
h97=place(97,35);assert h97['gcd']==[1]
print('degree-preserving 97,35: complete 5-by-5 resultant is a unit after reduction; original quintics have no common finite root')
for p,t in [(101,17),(103,3)]:assert len(place(p,t)['gcd'])==2
print('101,17 and 103,3 are nonproof controls only (degree-one common factor after each reduction)')
s=json.dumps(h97,sort_keys=True,separators=(',',':'))+'\n';j=R/'proof-place.json'
if os.environ.get('RK8_EMIT')=='1':j.write_text(s)
else:assert j.read_text()==s
