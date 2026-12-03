"""Literal open original-coordinate audit; no arithmetic or interpolation code from the generator."""
import argparse,ast,gzip,hashlib,json,math,re,sys
from pathlib import Path
from flint import fmpq_poly as Q
sys.set_int_max_str_digits(0)
p=argparse.ArgumentParser();p.add_argument('--repo',type=Path,required=True);p.add_argument('--witness',type=Path,default=Path(__file__).with_name('original-witness.json.gz'));a=p.parse_args()
ai=a.repo/'ai-generated';src=ai/'lean/RKCert/ReviewedNative';facs=json.loads((ai/'research/sdirk-eight-ten-stage-depth-seven-finite-real-diagonals/candidates.json').read_text())['factors']
raw=gzip.decompress(a.witness.read_bytes());R=json.loads(raw);assert [q['d'] for q in R]==[7,28]
for record in R:
 d=record['d'];P=Q(facs['d'+str(d)]);data=(src/f'SDIRK8DelayedPhaseData{d}.lean').read_text()
 def coeff(k):
  grab=lambda s:re.search(r'^def '+k+s+r' : \w+:=(.*)$',data,re.M)[1]
  return (Q(ast.literal_eval(grab('N')))/int(grab('D')))%P
 if d==7:sh=coeff('shift7');pr=coeff('product7');S=1+sh;T=pr-sh
 else:S=T=Q(0)
 class Pair:
  def __init__(self,x=0,y=0):
   if isinstance(x,Pair):self.x,self.y=x.x,x.y
   else:self.x,self.y=Q(x)%P,Q(y)%P
  def __add__(x,y):y=Pair(y);return Pair(x.x+y.x,x.y+y.y)
  __radd__=__add__
  def __neg__(x):return Pair(-x.x,-x.y)
  def __sub__(x,y):return x+-Pair(y)
  def __rsub__(x,y):return -x+y
  def __mul__(x,y):
   y=Pair(y);v=x.y*y.y;return Pair(x.x*y.x+T*v,x.x*y.y+x.y*y.x+S*v)
  __rmul__=__mul__
  def __eq__(x,y):y=Pair(y);return x.x==y.x and x.y==y.y
  def rat(x,i):return Pair(x.x/i,x.y/i)
 def dec(q):
  n,s,t=q;assert n>0 and len(s)<=d and len(t)<=d and (d==7 or not t)
  assert math.gcd(n,*s,*t)==1 and all(not k or k[-1] for k in [s,t])
  return Pair(Q(s)/n,Q(t)/n)
 def arr(k):return [dec(z) for z in record[k]]
 def ev(f,x):
  r=Pair()
  for n in reversed(f):r=x*r+n
  return r
 def add(f,h):
  return [(f[i] if i<len(f) else Pair())+(h[i] if i<len(h) else Pair()) for i in range(max(len(f),len(h)))]
 def sc(f,k):return [x*k for x in f]
 def mul(f,h):
  u=[Pair()]*(len(f)+len(h)-1)
  for i,x in enumerate(f):
   for j,y in enumerate(h):u[i+j]=u[i+j]+x*y
  return u
 def powers(f,k):
  a=[w]
  for i in range(k):a=mul(a,f)
  return a
 def pw(x,k):
  r=w
  for _ in range(k):r*=x
  return r
 def hull(roots):
  r=[w]
  for v in roots:r=mul(r,[-v,w])
  return r
 def inte(f):return sum((a.rat(i+1) for i,a in enumerate(f)),zero)
 def moment(values,q):return sum((c*values[i] for i,c in enumerate(q)),zero)
 zero=Pair();w=Pair(1);g=Pair(Q([0,1]));x=Pair(0,1) if d==7 else Pair(coeff('clock28'));y=x-Pair(sh) if d==7 else 1-x
 ig=dec(record['ig']);assert ig*g==1;X=(1-y)*ig-1;Z=(3*X).rat(2);hx=x*ig-1;hz=(3*hx).rat(2);fixed=[zero,X,Z]
 assert arr('fixed')==fixed
 # Group physical integrations by the number of actual primitives.
 # The binomial coefficient counts the positions of the scalar -g, and k primitives yield s^k/k!.
 def Npow1(k):return [(pw(-g,k-i)*math.comb(k,i)).rat(math.factorial(i)) for i in range(k+1)]
 n2,n3=Npow1(2),Npow1(3);e=mul([-x,w],n2);t=[zero,w];back=[w,-w]
 def translated(q,lin):
  v=[zero]
  for c in reversed(q):v=add(mul(v,lin),[c])
  while len(v)>1 and v[-1]==0:v.pop()
  return v
 L=inte(Npow1(7));ctr=inte(mul(e,translated(Npow1(4),back)))
 r=sc(add(sc(e,L),sc(n3,-ctr)),40320**2);assert arr('r')==r
 j=[ig-1,-ig];h=[-w,ig];U=mul(add(add(powers(h,2),sc(h,-2)),[-w]),mul(add(h,[-hx]),add(h,[-hz])))
 Uj=translated(U,[1-g,-g]);assert arr('Uj')==Uj
 M=[inte(mul(r,powers(j,k))) for k in range(5)];V=[inte(mul(U,powers(j,k))) for k in range(5)];sq=[inte(mul(mul(r,r),powers(j,k))) for k in range(2)]
 assert M==arr('M') and V==arr('V') and sq==arr('square')
 h2=sc(translated(n2,back),ig*ig);kap=add(add([w],sc(j,2)),sc(powers(j,2),-1))
 Y=[inte(mul(mul(r,h2),powers(j,k))) for k in range(2)];C=[-inte(mul(mul(U,kap),powers(j,k))).rat(2) for k in range(2)]
 assert Y==arr('Y') and C==arr('C');rho=arr('rho');eps=arr('eps')
 for start,q in [(Y,rho),(C,eps)]:assert q[0]+q[1]==start[0] and X*q[0]+Z*q[1]==start[1]
 assert all(v*b==1 for v,b in zip([g,X,Z,Z-X,*rho,*eps],arr('inverses')))
 k=arr('ratio');ki=arr('ratioInv');rf=arr('rfix');fi=[hull(fixed[:i]+fixed[i+1:]) for i in range(3)]
 assert all(u*v==1 for u,v in zip(k,ki)) and k[1]*rho[0]==eps[0] and k[2]*rho[1]==eps[1]
 assert all(v*ev(q,s)==1 for q,s,v in zip(fi,fixed,arr('denInv')))
 assert all(k[i]*rf[i]==ev(Uj,fixed[i]) for i in range(3))
 A,Ar,J,K=map(arr,['P','reflect','left','right']);assert list(map(len,[A,Ar,J,K]))==[7,7,6,6]
 for t0 in [*map(Pair,range(7)),X,2-X,Z,2-Z]:
  o=2-t0
  def literal(t0):
   o=2-t0;sm=[];sv=[]
   for i in range(3):
    q=hull([t0,o]+fixed[:i]+fixed[i+1:]);sm.append(moment(M,q));sv.append(moment(V,q))
   la=ev(arr('lambda'),t0)
   assert all(k[i]*sm[i]==sv[i]+la for i in range(3))
   assert all(ev([dec(n) for n in rr],t0)==vv for rr,vv in zip(record['mfix'],sm))
   assert all(ev([dec(n) for n in rr],t0)==vv for rr,vv in zip(record['vfix'],sv))
   c=hull(fixed+[o]);m=moment(M,c);v=moment(V,c)+la
   b=ev(hull(fixed),t0)*(sq[1]-o*sq[0])
   for i in range(3):b+=rf[i]*arr('denInv')[i]*ev(fi[i],t0)*sm[i]
   assert (m,v,b)==tuple(ev(arr(key),t0) for key in ['donorMu','donorMass','donorSquare'])
   return b*v-ev(Uj,t0)*m*m
  assert literal(t0)==ev(A,t0) and literal(o)==ev(Ar,t0)==ev(A,o)
 for i in range(12):
  q=sum((f[j]*v[i-j] for f,v in [(A,J),(Ar,K)] for j in range(7) if 0<=i-j<6),zero)
  assert q==int(i==0)
 print('d',d,'literal primitive counts, 2 signed marks, 3 fixed site relations; both raw sextics at 7 rational points and 4 collision values; 12 original Bezout coefficients')
print('verified whole archive',len(raw),hashlib.sha256(raw).hexdigest())
