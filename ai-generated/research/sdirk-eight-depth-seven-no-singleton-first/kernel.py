from pathlib import Path
import json,os
R=Path(__file__).resolve().parent;d=json.loads((R/'controls.json').read_text());name='SDIRK8DepthSevenInitialDouble';s='''module

public import Init

@[expose] public section
namespace RKCert.Portable.SDIRK8DepthSevenInitialDouble

structure Check where
  p : Int
  g : Int
  c : List Int
  n : List (List Int)
  w : List (List Int)
  z : Int
def dot (x y : List Int) : Int := (x.zipWith (· * ·) y).sum
def holds (d : Check) : Bool := Id.run do
  let ok := (List.range 5).all fun j =>
    (d.w[j]![j]! % d.p != 0) &&
    (d.n[j]!.sum+d.g-d.c[j]!) % d.p == 0 &&
    (List.range j).all fun k =>
      (((List.range (j+1)).map (fun i => d.w[j]![i]! * (d.n[i]![k]?.getD 0))).sum -
        d.w[j-1]![k]!) % d.p == 0
  let twice := (List.range 5).map fun j =>
    2*(d.g*d.c[j]! + dot d.n[j]! d.c) - (d.c[j]!)^2
  return ok && (dot d.w[4]! (twice.map (fun x => x^2)) - 4*d.z)%d.p == 0 && d.z%d.p != 0
'''
for i,v in enumerate(d):
 fmt=lambda n:str(n).replace(' ','');s+=f'def rec{i} : Check := ⟨'+','.join(fmt(v[k]) for k in ('p','g','c','rows','weights','moment'))+'⟩\n'
s+='theorem paidSquareControls : holds rec0 = true ∧ holds rec1 = true := by decide\nend RKCert.Portable.SDIRK8DepthSevenInitialDouble\n'
out=R.parents[1]/'lean/RKCert/ReviewedNative'/(name+'.lean')
if os.environ.get('RK8_EMIT')=='1':out.write_text(s)
else:assert out.read_text()==s
