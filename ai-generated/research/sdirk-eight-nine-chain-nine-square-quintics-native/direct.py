"""Stdlib-only direct convolution, including the sixth square coefficient and
all ten coefficients of the original Bézout identity. No sample interpolation."""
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
 def table(key,source=None,nrows=9):
  q=(text if source is None else source).split('def '+key+' ',1)[1].split('\n\n',1)[0]
  ans=[]
  for ii,n,a,b in re.findall(r'\| (\d+|_)=>atom (\d+) (\[.*?\]) (\[.*?\])',q):
   assert ii==(str(len(ans))if len(ans)<nrows-1 else '_')
   ans.append(E(scale(Q(1,int(n)+1),literal_eval(a)),scale(Q(1,int(n)+1),literal_eval(b))))
  assert len(ans)==nrows
  return ans
 g=E((0,1));Y=E((),(1,));zero=E(0);one=E(1)
 sites=table('sites');text2=(src/f'SDIRK8NineFit{x}D{d}Data.lean').read_text();pw=(src/f'SDIRK8NineFit{x}D{d}Powers.lean').read_text()
 wb,ws,hb,hs=[table(k,text2)for k in ['wZero','wSlope','hZero','hSlope']]
 # Rebuild cardinal denominators and integrate the degree-eight cardinal numerators
 # directly as ∫_0^1 X^j=1/(j+1), independent of the generation recurrences.
 def nodal(skip):
  p=[one]
  for j,c in enumerate(sites):
   if j==skip:continue
   p=[u-c*z for u,z in zip([zero]+p,p+[zero])]
  at=sum((c0*sites[skip]**j for j,c0 in enumerate(p)),zero)
  off=sum((c0*Q(1,j+1)for j,c0 in enumerate(p)),zero)
  return at,off
 Ds=[]
 for i,c in enumerate(sites):
  D,off=nodal(i);Ds.append(D)
  assert D*wb[i]==off and D*ws[i]==one and off==dec(v['mass'][i])
  assert D*hb[i]==dec(v['H'][i][0]) and D*hs[i]==dec(v['H'][i][1])
  if i<4 and i!=2-x:
   t=x*g
   defect=2*(g*c+sum((t*sites[j]for j in range(i)),zero))-c*c
   assert hb[i]==defect*wb[i] and hs[i]==defect*ws[i]
 pows=[[one for _ in sites],sites]+[table('cPow'+str(k),pw)for k in range(2,9)]
 for k in range(1,9):
  for i,c in enumerate(sites):assert pows[k][i]==pows[k-1][i]*c
 for k in range(9):
  def dot(w):return sum((a*c**k for a,c in zip(w,sites)),zero)
  assert dot(wb)==Q(1,k+1) and dot(ws)==int(k==8)
  if k<6:assert dot(hb)==zero and dot(hs)==zero
 # Parse the compressed native constants themselves, then compare to original
 # numerators before doing any cofactor arithmetic.
 native=(src/f'SDIRK8NineQuint{x}D{d}Data.lean').read_text()
 q=[table('quint'+str(k),native,6)for k in (0,1)]
 coeff=[table('bez'+str(k),(src/f'SDIRK8NineQuint{x}D{d}BezData{k}.lean').read_text(),5)for k in (0,1)]
 mult=[table('mult'+str(k),native)for k in (0,1)]
 advance=prod(Ds[4:],start=one);late=list(range(4,9));rep=2-x
 for k in (0,1):
  assert [advance*a for a in q[k]]==list(map(dec,v['square'][k]))
  assert coeff[k]==[advance*dec(a)for a in v['bez'][k]]
 def Pmul(a,b):
  z=[zero]*(len(a)+len(b)-1)
  for i,x in enumerate(a):
   for j,y in enumerate(b):z[i+j]=z[i+j]+x*y
  return z
 for k in (0,1):
  literal=[zero]*7
  for i,c in enumerate(sites):
   if i<4:
    op=2*(g*c+sum((x*g*sites[j]for j in range(i)),zero))-c*c
    factor=(c-sites[rep])*c**k*op**2
    blocks=[[wb[j],ws[j]]for j in [i]+late]
   else:
    factor=(c-sites[rep])*c**k
    blocks=[[hb[i],hs[i]]]*2+[[wb[j],ws[j]]for j in late if j!=i]
   assert factor==mult[k][i] and len(blocks)==6
   w=[factor]
   for a in blocks:w=Pmul(w,a)
   literal=[a+b for a,b in zip(literal,w)]
  assert literal==q[k]+[zero]
 A,B=(Pmul(l,r)for l,r in zip(coeff,q));assert [s+t for s,t in zip(A,B)]==[one]+[zero]*9
 assert all(v0[-1]!=zero for v0 in q+coeff)
 print('phase',x,'degree',d,': all 7 uncompressed coefficients of each six-factor physical square; sixth coefficient zero, both literal quintics; 10 Bezout coefficients sum to 1; native normalization checked against all 22 archived original constants.')
for v in json.loads(raw):check(v)
print('The only rescaling is the product of the five late clock denominators; there is no mass denominator or chosen real root.')
