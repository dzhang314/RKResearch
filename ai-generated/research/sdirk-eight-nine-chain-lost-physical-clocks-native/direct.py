"""Stdlib only: literal (J-g) integration of the three original middle clock
reads and a product check on every prefix inverse transcribed from Lean."""
from ast import literal_eval
from fractions import Fraction as Q
from math import factorial,prod
from pathlib import Path
import hashlib,json,lzma,re
r=Path(__file__).resolve().parent;src=r.parents[1]/'lean/RKCert/ReviewedNative'
raw=lzma.decompress((r.parent/'sdirk-eight-nine-chain-lost-nine-pooled-squares/witness.json.xz').read_bytes())
assert hashlib.sha256(raw).hexdigest()=='285e573b121777db38484c2127f5103b2695d70edb89f4069d1f195241a9107b'
def trim(a):
 a=list(a)
 while a and not a[-1]:a.pop()
 return tuple(a)
def add(a,b):return trim((a[i]if i<len(a)else 0)+(b[i]if i<len(b)else 0)for i in range(max(len(a),len(b))))
def scale(t,a):return trim(t*v for v in a)
def mul(a,b):
 c=[0]*max(0,len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):c[i+j]+=x*y
 return trim(c)
def read(v):return scale(Q(1,v[0]),v[1])
def check(v):
 x=v['x'];f=v['G'];d=len(f)-1;h=list(map(read,v['h']));assert h[-1]==(1,) and f[0]!=0
 def red(a):
  a=trim(a)
  while len(a)>d:a=add(a,(0,)*(len(a)-len(f))+scale(-Q(a[-1],f[-1]),f))
  return a
 def conj(a,b):return red(mul(a,b))
 class E:
  def __init__(self,a=(),b=()):
   if isinstance(a,E):self.a,self.b=a.a,a.b
   else:
    self.a=red((a,)if isinstance(a,(int,Q))else a);self.b=red(b)
    if len(h)==2:self.a=add(self.a,scale(-1,conj(self.b,h[0])));self.b=()
  def __add__(self,j):
   j=E(j);return E(add(self.a,j.a),add(self.b,j.b))
  __radd__=__add__
  def __neg__(self):return E(scale(-1,self.a),scale(-1,self.b))
  def __sub__(self,j):return self+(-E(j))
  def __rsub__(self,j):return E(j)+(-self)
  def __mul__(self,j):
   j=E(j);bb=conj(self.b,j.b)
   return E(add(conj(self.a,j.a),scale(-1,conj(bb,h[0]))),
    add(add(conj(self.a,j.b),conj(self.b,j.a)),scale(-1,conj(bb,h[1]))))
  __rmul__=__mul__
  def __pow__(self,n):return prod([self]*n,start=E(1))
  def __eq__(self,j):j=E(j);return self.a==j.a and self.b==j.b
 def dec(v):return E(read(v[0]),read(v[1]))
 text=(src/f'SDIRK8NineClock{x}D{d}Data.lean').read_text()
 def table(key):
  q=text.split('def '+key+' ',1)[1].split('\n\n',1)[0]
  ans=[]
  for ii,n,a,b in re.findall(r'\| (\d+|_)=>atom (\d+) (\[.*?\]) (\[.*?\])',q):
   assert ii==(str(len(ans))if len(ans)<8 else '_')
   ans.append(E(scale(Q(1,int(n)+1),literal_eval(a)),scale(Q(1,int(n)+1),literal_eval(b))))
  assert len(ans)==9
  return ans
 g=E((0,1));Y=E((),(1,));zero=E(0);one=E(1)
 def hop(p):return [u-v*g for u,v in zip([zero]+[a*Q(1,i+1)for i,a in enumerate(p)],p+[zero])]
 def mark(p,a=0):return [u-a*v for u,v in zip([zero]+p,p+[zero])]
 def balance(t):
  n=hop([one]);C=mark(n,g+t);N=hop(n)
  return [(3*t-2*g)*g**2*a-(4*t*g**2-(g*g+2*g*t-t*t)*(2*g-t))*b for a,b in zip(C,N)]
 def pair(p,q):
  return sum((a*b*Q(factorial(i)*factorial(j),factorial(i+j+1))for i,a in enumerate(p)for j,b in enumerate(q)),zero)
 p=balance(x*g);other=balance(g*Y);p1=hop(p);p2=hop(p1);den=pair(p2,other)
 assert den*4*dec(v['stampInv'])==g**6 # f(0) != 0, so g is a unit on every component
 clock=table('sites');inv=table('prefixInv')
 ten=list(map(dec,v['clock']));assert ten[:4]+ten[5:]==clock
 assert ten[:4]==[g+j*x*g for j in range(4)]
 assert ten[4]==(3-x)*g and ten[4]==ten[2-x]
 assert ten[4:7][2]+ten[4]==2*ten[5]
 assert ten[7:]==[1-g-j*g*Y for j in (2,1,0)]
 for i,P in enumerate([hop(hop(mark(p))),hop(mark(p1)),mark(p2)]):assert ten[i+4]*den==pair(P,other)
 for i in range(9):assert inv[i]*prod((clock[i]-j for j in clock[:i]),start=one)==one
 assert prod((clock[i]-clock[j]for i in range(9)for j in range(i)),start=one)*dec(v['vandInv'])==one
 print('phase',x,'base degree',d,'opposite degree',len(h)-1,': three physical middle stamps by beta integrals, exact dupe',2-x,', nine ordered site representatives, nine prefix units and one full 36-gap unit all verified.')
for v in json.loads(raw):check(v)
print('Every specialization retains the 36 gaps; no scalar root chosen and no output mass inverted.')
