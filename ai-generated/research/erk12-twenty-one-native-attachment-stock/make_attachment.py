"""Produce exact sparse attachment checks in the literal quadratic root tower."""
from dataclasses import dataclass
from fractions import Fraction as Qf
from flint import fmpq as Q, fmpq_poly as P
from hashlib import sha256
from pathlib import Path
from math import lcm
import gzip,json,sys
trace,literal,out=sys.argv[1:4]
def get(f,ds):
 with gzip.open(f,'rb') as p:d=p.read()
 assert sha256(d).hexdigest()==ds
 return json.loads(d)
T=get(trace,'29af679239def6849b8d7cd520987fc853464d44ec7df67fb0f451b7c6366cf7')
D=get(literal,'69b89f8861c4f57bbd8ebeb6d7d8746247e6d981006801f894a7cb8564759a18')
OUT=Path(out);OUT.mkdir(parents=True,exist_ok=True)
def fld(raw):return P([Q(x) for x in raw])
vpoly=fld(D['vpoly']); s2=fld(D['s2']);tp=fld(D['t'])
def coeffden(ps):return lcm(*(int(t.denominator)for p in ps for t in p.coeffs()))
spden=coeffden([s2]); SP=s2*spden
Pden=coeffden([vpoly]); PZ=vpoly*Pden
assert Pden==5295825840380625
decode=lambda p: tuple(fld(x)for x in p)
A=[[decode(p)for p in R]for R in T['rawA']]
b=[decode(p)for p in T['rawb']]
c=[decode(p)for p in D['c']]
Z=P();I=P([1]);one=(I,Z);zero=(Z,Z)
def fadd(x,y):return tuple(a+b for a,b in zip(x,y))
def fscale(x,y):return tuple(a*y for a in x)
def fmul(x,y):return ((x[0]*y[0]+(x[1]*y[1]%vpoly)*s2)%vpoly,(x[0]*y[1]+x[1]*y[0])%vpoly)
def finv(x):
 n=(x[0]*x[0]-(x[1]*x[1]%vpoly)*s2)%vpoly
 g,coef,_=n.xgcd(vpoly);assert g.degree()==0
 b=coef/g[0]
 return (x[0]*b%vpoly,-x[1]*b%vpoly)
def fsum(xs):
 y=zero
 for x in xs:y=fadd(y,x)
 return y
def den(a):return coeffden(a)
def nreport(n): return str(n) if n>=0 else '('+str(n)+')'
def lp(p):
 cc=p.coeffs()
 assert all(t.denominator==1 for t in cc)
 return '['+','.join(nreport(int(t))for t in cc)+']'
def ls(vals):return '['+','.join(nreport(x) for x in vals)+']'
def reading(pair,scale=None):
 d=den(pair) if scale is None else scale
 return '⟨('+lp(pair[0]*d)+','+lp(pair[1]*d)+'),'+str(d)+'⟩'
def radd(x,y):return fadd(x,y)
def ppabs(p):return sum(abs(int(c))for c in p.coeffs())
@dataclass
class E:
 p:P; h:int
 def __add__(self,y):return E(self.p+y.p,self.h+y.h)
 def __sub__(self,y):return E(self.p-y.p,self.h+y.h)
 def __mul__(self,y):return E(self.p*y.p,self.h*y.h)
 def sc(self,y):return E(self.p*y,self.h*abs(y))
def atom(p):return E(p,ppabs(p))
@dataclass
class Fmt:
 a:E; b:E; d:int
 def mul(self,y):
  return Fmt((self.a*y.a).sc(spden)+atom(SP)*(self.b*y.b),
             (self.a*y.b+self.b*y.a).sc(spden),spden*self.d*y.d)
 def scale(self,p,q):return Fmt(self.a.sc(p),self.b.sc(p),q*self.d)
def rt(x,d=None):
 if d is None:d=den(x)
 return Fmt(atom(x[0]*d),atom(x[1]*d),d)
def sh(ts):
 d=lcm(*(t.d for t in ts))
 assert d>0
 ks=[d//t.d for t in ts]
 x,y=atom(Z),atom(Z)
 for t,k in zip(ts,ks):x=x+t.a.sc(k);y=y+t.b.sc(k)
 return Fmt(x,y,d),ks
def cert(e):
 q,r=divmod(e.p,PZ);assert not r,('not divisible',e.p.degree())
 d=coeffden([q]); qq=q*d
 B=abs(d)*e.h+ppabs(PZ)*ppabs(qq)
 bits=max(1,B.bit_length()+1)
 return f'⟨{bits},{d},{lp(qq)}⟩'
def comp(a,b):
 return '⟨'+cert(a.a.sc(b.d)-b.a.sc(a.d))+','+cert(a.b.sc(b.d)-b.b.sc(a.d))+'⟩'
def sh_recipe(ts,expected):
 q,ks=sh(ts)
 return '⟨'+str(q.d)+','+ls(ks)+','+comp(q,expected)+'⟩'
def module(imports,body):
 return ''.join(f'import {x}\n'for x in imports)+('namespace ERK12Native.Attach\nopen ERK12Native.Root QuadPacked\n'
    'noncomputable section\nset_option maxHeartbeats 0\nset_option maxRecDepth 30000\n'+body+
    '\nend\nend ERK12Native.Attach\n')
aliases=dict(D['aliases']); pi=[]
for i in range(29):pi.append(pi[aliases[i]] if i in aliases else len(set(pi)))
clks=[zero,(P([Q(1,3)]),Z),(P([Q(2,3)]),Z),(P([Q(1,2)]),Z),one]
clks += [(P([Q(1,2)]),P([Q(k,2)])) for k in (-1,1)]
clks += [(P([Q(1,2),Q(k,2)]),Z) for k in (-1,1)]
clks += [(P([Q(1,2)])+tp*Q(k,2),Z) for k in (-1,1)]
clkIds=[clks.index(q)for q in c]
clkRaw=[clkIds[pi[9+i]]for i in range(20)]
rawDen=[coeffden([p for xy in row for p in xy]) for row in A]; rbDen=coeffden([p for xy in b for p in xy])
cp=[]
for i,k in enumerate(clks):
 data=[one]
 for j in range(1,12):data.append(fmul(data[-1],k))
 cp.append(data)
 pp=f'def power{i:02} : Nat → Reading\n  | 0 => oneRead\n  | 1 => Physical.clk {i}\n'
 pp+=''.join(f'  | {j} => {reading(data[j])}\n'for j in range(2,12))
 pp+='  | _ => zeroRead\n'
 pp+=f'def powerCert{i:02} : Nat → CellCert\n'
 pp+=''.join(f'  | {j} => {comp(rt(k).mul(rt(data[j])),rt(data[j+1]))}\n' for j in range(11))
 pp+='  | _ => ⟨⟨1,1,[]⟩,⟨1,1,[]⟩⟩\n'
 pp+=f'''theorem powerPos{i:02} : (List.range 12).all (fun k=>decide (0 < (power{i:02} k).den))=true := by decide +kernel
theorem powerCheck{i:02} : (List.range 11).all (fun k=>
    clockPrimitiveCheck {i} (power{i:02} k) (power{i:02} (k+1)) (powerCert{i:02} k))=true := by decide +kernel
'''
 (OUT/f'Pow{i:02}.lean').write_text(module(['AttachCore'],pp))
body='def powers : Powers\n'+''.join(f'  | {i},j => power{i:02} j\n'for i in range(11))+'  | _,_ => zeroRead\n'
body+='def powerCert : Nat→Nat→CellCert\n'+''.join(f'  | {i},j => powerCert{i:02} j\n'for i in range(11))+'  | _,_ => ⟨⟨1,1,[]⟩,⟨1,1,[]⟩⟩\n'
src='  have H : '+' ∨ '.join(f'i={j}'for j in range(11))+' := by omega\n'+'  rcases H with '+'|'.join('rfl'for _ in range(11))+'\n'
body+='theorem powersPos (i : Nat) (hi : i<11) : (List.range 12).all (fun k=>decide (0 < (powers i k).den))=true := by\n'+src
body+=''.join(f'  · exact powerPos{i:02}\n'for i in range(11))
body+='''theorem powersStep (i : Nat) (hi : i<11) : (List.range 11).all (fun k=>
    clockPrimitiveCheck i (powers i k) (powers i (k+1)) (powerCert i k))=true := by
'''+src+''.join(f'  · exact powerCheck{i:02}\n'for i in range(11))
body+='''theorem powersZero (i : Nat) (hi : i<11) : powers i 0 = oneRead := by
'''+src+''.join('  · rfl\n'for _ in range(11))
(OUT/'PowersData.lean').write_text(module([f'Pow{i:02}'for i in range(11)],body))
DF=[[2*decode(p)[0] for p in R]for R in T['forward_decoder']]
assert all(v.degree()<=0 and v[0].denominator==1 for R in DF for v in R)
DF=[[int(v[0])for v in R]for R in DF]
for i in range(20):
 R=A[9+i]; sid=[j for j in range(i)if R[9+j]!=zero]
 nums=[]; encm=[]; encc=[]
 for k in range(5):
  x=cp[clkRaw[i]][k+1];fs=fscale(x,Q(1,k+1)); terms=[rt(x).scale(1,k+1)]
  for j in sid:
   tij=R[9+j]; cj=cp[clkRaw[j]][k]
   fs=fadd(fs,fscale(fmul(tij,cj),-1))
   terms.append(rt(tij,rawDen[9+i]).mul(rt(cj)).scale(-1,1))
  nums.append(fs)
  encm.append(sh_recipe(terms,rt(fs)))
 for j in range(9):
  ts=[rt(nums[k]).scale(DF[k][j],2)for k in range(5)]
  ex=fsum(fscale(nums[k],Q(DF[k][j],2))for k in range(5))
  assert ex==R[j]
  encc.append(sh_recipe(ts,rt(R[j],rawDen[9+i])))
 inv=finv(b[9+i]); ic=comp(rt(b[9+i],rbDen).mul(rt(inv)),rt(one))
 rr=f'def attachRow{i:02} : RowPacket := ⟨{ls(sid)},['+','.join(reading(p) for p in nums)+'],['+','.join(encm)+'],['+','.join(encc)+']⟩\n'
 rr+=f'theorem attachRow{i:02}_ok : (attachRow{i:02}.check powers {i})=true := by decide +kernel\n'
 rr+=f'def invWeight{i:02} : Reading := {reading(inv)}\n'
 rr+=f'def invCert{i:02} : CellCert := {ic}\n'
 rr+=f'theorem invWeight{i:02}_ok : invCheck {i} invWeight{i:02} invCert{i:02}=true := by decide +kernel\n'
 (OUT/f'Attach{i:02}.lean').write_text(module(['PowersData'],rr))
body='def packet : Nat→RowPacket\n'+''.join(f'  | {i} => attachRow{i:02}\n'for i in range(20))+'  | _ => ⟨[],[],[],[]⟩\n'
body+='def invertWeight : Nat→Reading\n'+''.join(f'  | {i} => invWeight{i:02}\n'for i in range(20))+'  | _ => zeroRead\n'
body+='def weightWitness : Nat→CellCert\n'+''.join(f'  | {i} => invCert{i:02}\n'for i in range(20))+'  | _ => ⟨⟨1,1,[]⟩,⟨1,1,[]⟩⟩\n'
src='  have H : '+' ∨ '.join(f'i={j}'for j in range(20))+' := by omega\n'+'  rcases H with '+'|'.join('rfl'for _ in range(20))+'\n'
body+='theorem packet_checked (i : Nat) (hi : i<20) : (packet i).check powers i=true := by\n'+src
body+=''.join(f'  · exact attachRow{i:02}_ok\n'for i in range(20))
body+='theorem inverse_checked (i : Nat) (hi : i<20) : invCheck i (invertWeight i) (weightWitness i)=true := by\n'+src
body+=''.join(f'  · exact invWeight{i:02}_ok\n'for i in range(20))
(OUT/'AttachmentData.lean').write_text(module([f'Attach{i:02}'for i in range(20)],body))
print('literal root, clock powers through eleven, 20x5 primitive moments, 20x9 attachments, 20 weighted units, exact quotient packets',flush=True)
