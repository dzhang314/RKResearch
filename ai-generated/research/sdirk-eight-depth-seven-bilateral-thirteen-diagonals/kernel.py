from pathlib import Path
from importlib.machinery import SourceFileLoader
from itertools import product
import json,os
R=Path(__file__).resolve().parent;lit=SourceFileLoader('literal',str(R.parent/'sdirk-eight-ten-stage-depth-seven-finite-real-diagonals/direct.py')).load_module()
def enc(a):return str(a).replace(' ','')
rows=[]
for d in json.loads((R/'controls.json').read_text()):
 p=d['p'];g=d['g'];rd=lambda w:lit.hor(lit.raw(w),g)%p;L=rd('AAAAAAA');tr=['AAC','AA','AAA'];rs=['CAA','AA','AAA']
 for x,y,obs in d['pairs']:
  f=(rd('AACAAAA')-x*rd('AAAAAA'))*pow(L,-1,p)%p;a=(rd('AACAAAA')-(1-y)*rd('AAAAAA'))*pow(L,-1,p)%p
  rdv=[[[rd(s+w+t) for t in rs] for s in tr] for w in ['', 'A','C']]
  rows.append('⟨'+','.join(map(enc,[p,g,x,y,L,rd('AACAAAA'),rd('AAAAAA'),[1,(-x)%p,(-f)%p],[(p-1),y,(-a)%p],rdv,obs]))+'⟩')
s='''module

public import Init

@[expose] public section
namespace RKCert.Portable.SDIRK8DepthSevenBilateralThirteen

structure Test where
  p : Nat
  g : Nat
  x : Nat
  y : Nat
  L : Nat
  marked : Nat
  shorter : Nat
  start : List Nat
  back : List Nat
  vals : List (List (List Nat))
  target : List Nat
def dot3 (p : Nat) (a b : List Nat) := (List.zipWith (·*·) a b).foldl (·+·) 0 % p
def valid (z : Test) : Bool :=
  let p := z.p; let a := z.start; let b := z.back
  let seen := z.vals.map (fun M => dot3 p a (M.map (fun row => dot3 p row b)))
  z.L != 0 && (z.marked+p^2-z.x*z.shorter + a[2]!*z.L)%p==0 &&
    (z.marked+p^2-((1+p-z.y)%p)*z.shorter + b[2]!*z.L)%p==0 && seen==z.target
'''
s+='def controls : List Test := [\n'+',\n'.join(rows)+']\n'
s+='''theorem CheckSixDelayedControls : controls.length=6 ∧ controls.all valid = true ∧
    (controls.filter (fun z => z.target==[0,0,0])).length=3 := by decide
end RKCert.Portable.SDIRK8DepthSevenBilateralThirteen
#print axioms RKCert.Portable.SDIRK8DepthSevenBilateralThirteen.CheckSixDelayedControls
'''
p=R.parents[1]/'lean/RKCert/ReviewedNative/SDIRK8DepthSevenBilateralThirteen.lean'
if os.environ.get('RK8_EMIT')=='1':p.write_text(s)
else:assert p.read_text()==s
print('six exact paid two-ended cubic controls transported')
