module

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
  ⟨73, 64, [64,10,29,72,11], [[],[19],[4,34],[69,17,68],[72,19,65,10]], [4,54,24,33,53], [19,10,67,3,3], [44,10,69,30,3], 34, [37,7,37], [3,69], [61,1,1], [43,38], [58,31,69,46], 42⟩,
  ⟨83, 45, [45,18,74,41,37], [[],[56],[3,26],[15,2,62],[5,75,5,73]], [58,14,33,37,67], [40,48,73,40,41], [6,9,61,5,41], 47, [42,60,80], [3,22], [66,58,1], [16,36], [8,55,13,31], 27⟩]

theorem twoCompletePhysicalGates : gates.length = 2 ∧ gates.all good = true := by decide

end RKCert.Portable.SDIRK8DepthEightThreeFiveImpossible

#print axioms RKCert.Portable.SDIRK8DepthEightThreeFiveImpossible.twoCompletePhysicalGates
