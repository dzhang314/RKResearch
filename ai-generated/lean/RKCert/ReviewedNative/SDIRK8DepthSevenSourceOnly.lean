module

public import Init

@[expose] public section
namespace RKCert.Portable.SDIRK8DepthSevenSourceOnly

structure BezoutControl where
  prime : Nat
  grade : Nat
  a : List Nat
  b : List Nat
  s : List Nat
  t : List Nat

def convolutionAt (a b : List Nat) (k : Nat) : Nat :=
  ((List.range (k+1)).map (fun j => a.getD j 0 * b.getD (k-j) 0)).sum

def isUnitIdentity (c : BezoutControl) : Bool :=
  c.a.length == c.grade+1 && c.b.length == c.grade+1 &&
  c.s.length ≤ c.grade && c.t.length ≤ c.grade &&
  c.a.getD c.grade 0 % c.prime != 0 && c.b.getD c.grade 0 % c.prime != 0 &&
  (List.range (2*c.grade+1)).all (fun k =>
    (convolutionAt c.a c.s k + convolutionAt c.b c.t k) % c.prime == (if k == 0 then 1 else 0))

def phases : List BezoutControl := [
  ⟨193, 4, [97,89,50,2,96], [153,29,173,102,71], [96,129,32], [6,111,41]⟩,
  ⟨193, 5, [8,23,95,42,110,179], [14,24,58,56,67,18], [16,106,63,46,176], [115,102,188,90,94]⟩,
  ⟨193, 5, [8,23,95,42,110,179], [14,24,58,56,67,18], [16,106,63,46,176], [115,102,188,90,94]⟩,
  ⟨193, 4, [191,89,30,22,91], [14,82,112,40,183], [69,5,94], [134,142,122]⟩,
  ⟨193, 5, [63,43,34,85,88,102], [41,7,46,59,11,15], [167,9,133,145,185], [120,153,33,125,93]⟩,
  ⟨193, 5, [63,43,34,85,88,102], [41,7,46,59,11,15], [167,9,133,145,185], [120,153,33,125,93]⟩,
  ⟨103, 4, [97,90,21,37,68], [80,36,11,74,33], [52,87,8], [67,8,99]⟩,
  ⟨103, 5, [0,7,14,10,7,11], [35,14,39,49,21,64], [71,47,73,78,3], [53,47,5,62,88]⟩,
  ⟨103, 5, [0,7,14,10,7,11], [35,14,39,49,21,64], [71,47,73,78,3], [53,47,5,62,88]⟩]

theorem sourceOnlyControlBezout : phases.length = 9 ∧ phases.all isUnitIdentity = true := by decide

end RKCert.Portable.SDIRK8DepthSevenSourceOnly

#print axioms RKCert.Portable.SDIRK8DepthSevenSourceOnly.sourceOnlyControlBezout
