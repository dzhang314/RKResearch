"""Untrusted accelerated reverse lookup: a suggested register is always checked against its opcode or rational literal."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from generated_lean import write_generated

from pathlib import Path
from fractions import Fraction as Q
from collections import defaultdict
import json
D = Path(__file__).resolve().parent
mapping = D / "generated-mapping.json"
if not mapping.is_file():
    mapping = D.parent / "erk11-seventeen-native-physical-bound" / "generated-mapping.json"
x = json.loads(mapping.read_text())
ops=x['operations'];const=x['literal'];cs={Q(*const[l]):i for i,(k,l,r)in enumerate(ops) if k==0}
dic={}
def put(k,a,b,o):
 if k in (2,4):a,b=min(a,b),max(a,b)
 key=(k,a,b)
 if key in dic:assert dic[key]==o
 dic[key]=o
for i,(k,l,r)in enumerate(ops):
 if k in (2,3,4,5):put(k,l,r,i)
for a,i in cs.items():
 for b,j in cs.items():
  for k,e in ((2,a+b),(4,a*b)):
   if e in cs and (k!=2 or (a!=0 and b!=0))and(k!=4 or (a not in(0,1)and b not in(0,1))):put(k,i,j,cs[e])
 for k,e in ((3,-a),(5,1/a if a else None)):
  if e is not None and e in cs:put(k,i,0,cs[e])
mod=8137
def key(k,a,b):return ((k*1741+a)*4051+b*953)%mod
arr=[[] for j in range(mod)]
for (k,a,b),o in sorted(dic.items()):arr[key(k,a,b)].append(o)
print('hint keys',len(dic),'mod',mod,'max collision',max(map(len,arr)))
xs=['import AdjData','namespace ERKPhysical','def bucketId (k a b : Nat) := ((k*1741+a)*4051+b*953)%'+str(mod)]
def an(xs):return '#['+', '.join(map(str,xs))+']'
# densely encode singleton/collision with a flat array's prefix index
parts=[i for ls in arr for i in ls]
bounds=[0]
for ls in arr:bounds.append(bounds[-1]+len(ls))
def data(name,ls):
 out=[]
 for base in range(0,len(ls),128):out+=['def '+name+str(base//128)+' : Array Nat := '+an(ls[base:base+128])]
 out+=['def '+name+' (i : Nat) : Nat := match i/128 with']+[' | '+str(j//128)+' => '+name+str(j//128)+'[i%128]!'for j in range(0,len(ls),128)]+[' | _ => 0']
 return out
xs+=data('entry',parts)+data('edge',bounds)+['def constIds : List Nat := ['+', '.join(map(str,cs.values()))+']','end ERKPhysical']
write_generated((D/'RefHints.lean'), '\n'.join(xs)+'\n')
