from pathlib import Path
import sys,json
R=Path(__file__).resolve().parent;n='SDIRK8DepthEightThreeFiveImpossible';f=R.parents[1]/'lean/RKCert/ReviewedNative'/(n+'.lean')
def ns(v):return '['+','.join(ns(x) if isinstance(x,list) else str(x) for x in v)+']'
s='''module

public import Init

@[expose] public section
namespace RKCert.Portable.SDIRK8DepthEightThreeFiveImpossible

structure Gate where
  p : Nat
  g : Nat
  clocks : List Nat
  taps : List (List Nat)
  defect : List Nat
  measure : List Nat
  pivots : List Nat
  square : Nat
  first : List Nat
  roots : List Nat
  pair : List Nat
  det : List Nat
  defectNum : List Nat
  nodal : Nat

def polyAt (p x : Nat) (a : List Nat) : Nat :=
  a.foldr (fun c z => (c + x*z) % p) 0

def nodalCoeffs (p : Nat) (xs : List Nat) : List Nat :=
  xs.foldl (fun a c =>
    (List.range (a.length+1)).map (fun i =>
      ((p+c-1)*a.getD i 0 + (if i == 0 then 0 else a.getD (i-1) 0)) % p)) [1]

def good (w : Gate) : Bool :=
  let dot := fun a b : List Nat => (a.zipWith (fun s t => s*t) b).sum
  let c := nodalCoeffs w.p w.clocks
  w.clocks.length == 5 && w.taps.length == 5 && w.defect.length == 5 &&
  w.pivots.all (fun x => x % w.p != 0) && w.first.all (fun x => x % w.p != 0) &&
  (List.range 5).all (fun i =>
    let t := w.clocks.getD i 0
    let row := w.taps.getD i []
    (row.sum + w.g) % w.p == t &&
    (2*(w.g*t+dot row w.clocks)) % w.p == (2*w.defect.getD i 0+t*t) % w.p) &&
  (dot w.measure w.defect) % w.p == 0 &&
  (dot w.measure (w.defect.map (fun x => x*x))) % w.p == w.square &&
  w.square % w.p != 0 &&
  (List.range w.p).filter (fun x => polyAt w.p x w.pair == 0) == w.roots &&
  w.roots.all (fun x => polyAt w.p x w.det != 0 && polyAt w.p x w.defectNum != 0) &&
  ((List.range 6).map (fun i => (720/(i+1))*c.getD i 0)).sum % w.p == (720*w.nodal) % w.p &&
  w.nodal % w.p != 0

def gates : List Gate := [
'''
a=[]
for r in json.loads((R/'controls.json').read_text()):
 v=[r['p'],r['g'],r['clocks'],r['taps'],r['defects'],r['rows'][-1],r['pivots'],r['longSquare'],r['firstThreeDefects'],r['thirdRoots'],r['shortPair'],r['thirdDet'],r['thirdDefectNumerator'],r['nodal']]
 a.append('  ⟨'+', '.join(ns(k) if isinstance(k,list) else str(k) for k in v)+'⟩')
s+=',\n'.join(a)+''']

theorem twoCompletePhysicalGates : gates.length = 2 ∧ gates.all good = true := by decide

end RKCert.Portable.SDIRK8DepthEightThreeFiveImpossible

#print axioms RKCert.Portable.SDIRK8DepthEightThreeFiveImpossible.twoCompletePhysicalGates
'''
if '--emit' in sys.argv:f.write_text(s)
else:assert f.read_text()==s
print('two complete physical gates with genuine tap defects, both third-clock roots and original reflected node integral transported to Init')
