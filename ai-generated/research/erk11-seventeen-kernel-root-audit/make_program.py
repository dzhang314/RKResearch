"""Deterministically compile exactly the eight frozen rational equations to a small SLP, with CSE."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from generated_lean import module_style

from fractions import Fraction as F
from pathlib import Path
import json,sys
ROOT=Path(__file__).resolve().parent;METH=ROOT/'../erk11-seventeen-double-real';sys.path.insert(0,str(METH))
from finish import equations
class E:
 __slots__=['i']
 def __init__(self,i):self.i=i
 def __add__(a,b):
  if a.val==0:return b
  if b.val==0:return a
  if a.val is not None and b.val is not None:return Q(a.val+b.val)
  return make(2,min(a.i,b.i),max(a.i,b.i))
 __radd__=__add__
 def __neg__(a):
  if a.val is not None:return Q(-a.val)
  if ops[a.i][0]==3:return E(ops[a.i][1])
  return make(3,a.i,0)
 def __sub__(a,b):return a+(-b)
 def __mul__(a,b):
  if a.val==0 or b.val==0:return Q(0)
  if a.val==1:return b
  if b.val==1:return a
  if a.val is not None and b.val is not None:return Q(a.val*b.val)
  return make(4,min(a.i,b.i),max(a.i,b.i))
 __rmul__=__mul__
 def __truediv__(a,b):
  if b.val is not None:return a*Q(1/b.val)
  return a*make(5,b.i,0)
 def __pow__(a,n):
  z=Q(1)
  for _ in range(n):z=z*a
  return z
 @property
 def val(a):
  op=ops[a.i];return F(op[1],op[2])if op[0]==0 else None
ops=[];ids={}
def make(k,a,b):
 key=(k,a,b)
 if key not in ids:ids[key]=len(ops);ops.append(key)
 return E(ids[key])
def Q(n,d=1):
 z=F(n,d);return make(0,z.numerator,z.denominator)
vars=[make(1,i,0)for i in range(8)]
outputs=[t.i for t in equations(vars,Q)[0]]
needed=set(outputs)
for i in range(len(ops)-1,-1,-1):
 if i not in needed:continue
 k,l,r=ops[i]
 if k>=2:needed.add(l)
 if k in (2,4):needed.add(r)
order=sorted(needed);rm={v:i for i,v in enumerate(order)}
ops2=[];consts=[]
for i in order:
 k,l,r=ops[i]
 if k==0:
  consts.append([l,r]);l=len(consts)-1;r=0
 elif k>=2:
  l=rm[l];r=rm[r]if k in (2,4)else 0
 ops2.append([k,l,r])
out=[rm[i]for i in outputs];base=16384
assert len(ops2)<base
data=json.loads((METH/'root.json').read_text())
def arr(s):return '#['+', '.join(map(str,s))+']'
def it(n):return str(n) if n>=0 else '('+str(n)+')'
def emit(v):return 'def '+v+'\n'
lines=['import Init','namespace ERKContraction','def radBits : Nat := '+str(data['radius_exponent']),'def scaleBits : Nat := '+str(data['bits']),'def center : Array Int := '+arr(map(it,data['center'])),'def preM : Array (Array Int) := '+arr(arr(map(it,rr))for rr in data['inverse']),'def constants : Array (Int × Nat) := '+arr('('+it(a)+', '+str(b)+')'for a,b in consts),'def outputs : Array Nat := '+arr(out),'def radix : Nat := '+str(base)]
packed=[(k*base+l)*base+r for k,l,r in ops2]
for j in range(0,len(packed),120):lines.append('def chunk'+str(j//120)+' : Array Nat := '+arr(packed[j:j+120]))
lines+=['def program : Array Nat := '+' ++ '.join('chunk'+str(j)for j in range((len(packed)+119)//120)),'end ERKContraction','']
text='\n'.join(lines);dest=ROOT/'Program.lean'
text=module_style(text)
if len(sys.argv)>1 and sys.argv[1]=='--write':dest.write_text(text)
else:assert dest.read_text()==text
print('8 direct rational residuals,',len(ops2),'reachable SSA operations including',len(consts),'rational constants;',sum(k==5 for k,l,r in ops2),'guarded inverses.')
