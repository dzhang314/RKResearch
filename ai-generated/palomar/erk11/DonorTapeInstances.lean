module

public import DonorTapePhysical

@[expose] public section

namespace ERKPhysical.Donor
open NativeScalar
open scoped Matrix
set_option maxRecDepth 7500
set_option maxHeartbeats 900000

private theorem clock8 : clock 8=v (donorNode[(8:Fin 17).val]!) := c8
private theorem clock9 : clock 9=v (donorNode[(9:Fin 17).val]!) := c9
private theorem clock10 : clock 10=v (donorNode[(10:Fin 17).val]!) := c10
private theorem clock11 : clock 11=v (donorNode[(11:Fin 17).val]!) := c11
private theorem clock12 : clock 12=v (donorNode[(12:Fin 17).val]!) := c12

/-- On each nonterminal donor of the true suffix, every row included
in the chronological linear solve is verified on the literal matrix.
The root pays precisely the remaining nontrivial defining residuals,
which are checked independently. -/
theorem chronologicallySolved (j : Fin 17) (first:8 ≤ j.val) (last:j.val ≤ 12)
    (i : Nat) (hi:i < 13-j.val) :
    (leftAdj i ᵥ* A) j=rightAdj i j := by
  have all : j.val=8∨j.val=9∨j.val=10∨j.val=11∨j.val=12 := by omega
  rcases all with j8|j9|j10|j11|j12
  · have je : j=(8:Fin 17) := Fin.ext j8
    subst j
    have h : i < tape5.width := hi
    exact solvedFromTape tape5 8 (by decide) rfl clock8
      gate5.1 gate5.2.1 gate5.2.2.1 gate5.2.2.2.1 gate5.2.2.2.2 i h
  · have je : j=(9:Fin 17) := Fin.ext j9
    subst j
    have h : i < tape4.width := hi
    exact solvedFromTape tape4 9 (by decide) rfl clock9
      gate4.1 gate4.2.1 gate4.2.2.1 gate4.2.2.2.1 gate4.2.2.2.2 i h
  · have je : j=(10:Fin 17) := Fin.ext j10
    subst j
    have h : i < tape3.width := hi
    exact solvedFromTape tape3 10 (by decide) rfl clock10
      gate3.1 gate3.2.1 gate3.2.2.1 gate3.2.2.2.1 gate3.2.2.2.2 i h
  · have je : j=(11:Fin 17) := Fin.ext j11
    subst j
    have h : i < tape2.width := hi
    exact solvedFromTape tape2 11 (by decide) rfl clock11
      gate2.1 gate2.2.1 gate2.2.2.1 gate2.2.2.2.1 gate2.2.2.2.2 i h
  · have je : j=(12:Fin 17) := Fin.ext j12
    subst j
    have h : i < tape1.width := hi
    exact solvedFromTape tape1 12 (by decide) rfl clock12
      gate1.1 gate1.2.1 gate1.2.2.1 gate1.2.2.2.1 gate1.2.2.2.2 i h

#print axioms chronologicallySolved
end ERKPhysical.Donor
