from pathlib import Path
import json,sys
R=Path(__file__).resolve().parent;n='SDIRK8DepthSevenDetectedEnds';mod=R.parents[1]/'lean/RKCert/ReviewedNative'/(n+'.lean')
def ns(v):return '['+','.join(map(str,v))+']'
s='''module

public import Init

@[expose] public section
namespace RKCert.Portable.SDIRK8DepthSevenDetectedEnds

structure Gate where
  p : Nat
  rear : Nat
  weights : List Nat
  ac : List Nat
  obstruction : Nat

def good (w : Gate) : Bool :=
  w.weights.length == 10 && 0 < w.obstruction && w.obstruction < w.p &&
    if w.rear == 0 then w.ac.isEmpty && w.weights.head? == some w.obstruction
    else w.ac.length == 10 && (w.weights.drop 5).all (fun b => 0 < b && b < w.p) &&
      ((20 * ((w.weights.zipWith (fun b x => b*x^2) w.ac).sum) + w.p - 1) % w.p == w.obstruction)

def gates : List Gate := [
'''
a=[]
for z in json.loads((R/'controls.json').read_text()):
 for t in z['results']:
  v=t['check'];a.append('  ⟨'+', '.join([str(z['p']),str(t['rear'][0]),ns(v['b']),ns(v.get('ac',[])),str(v.get('res',v['b'][0]))])+'⟩')
s+=',\n'.join(a)+''']

theorem detectedDoubleEndsArithmetic : gates.length = 6 ∧ gates.all good = true := by decide

end RKCert.Portable.SDIRK8DepthSevenDetectedEnds

#print axioms RKCert.Portable.SDIRK8DepthSevenDetectedEnds.detectedDoubleEndsArithmetic
'''
if '--emit' in sys.argv:mod.write_text(s)
else:assert mod.read_text()==s
print('six finite endpoint obstructions match the source-linked stock Init declaration')
