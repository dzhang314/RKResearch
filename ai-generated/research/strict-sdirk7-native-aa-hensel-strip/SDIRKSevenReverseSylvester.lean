module
public import SDIRKSevenReciprocalResultant
import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section
namespace RKResearch.Certified.CoefficientResultant

open scoped Matrix
variable {R : Type*} [CommRing R]

/-- Row permutation reversing each Sylvester shift block. -/
def reverseRowBlocks (d e : Nat) : Equiv.Perm (Fin (d+e)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr Fin.revPerm Fin.revPerm).trans finSumFinEquiv)

@[simp] theorem reverseRowBlocks_left (d e : Nat) (i : Fin d) :
    reverseRowBlocks d e (Fin.castAdd e i)=Fin.castAdd e i.rev := by
  simp [reverseRowBlocks,Equiv.sumCongr_apply]

@[simp] theorem reverseRowBlocks_right (d e : Nat) (i : Fin e) :
    reverseRowBlocks d e (Fin.natAdd d i)=Fin.natAdd d i.rev := by
  simp [reverseRowBlocks,Equiv.sumCongr_apply]

theorem shiftedCoeff_reverse {n k N : Nat} (a : Fin (n+1)→R) (s : Fin k) (j : Fin N)
    (hN : N=k+n) :
    shiftedCoeff (fun i=>a i.rev) s.val j.val=shiftedCoeff a s.rev.val j.rev.val := by
  have ks := s.isLt
  have kj := j.isLt
  have guard : (s.val≤j.val ∧ j.val≤s.val+n) ↔ (s.rev.val≤j.rev.val ∧ j.rev.val≤s.rev.val+n) := by
    simp only [Fin.val_rev]
    omega
  by_cases h : s.val≤j.val ∧ j.val≤s.val+n
  · have h2 := guard.mp h
    rw [shiftedCoeff,shiftedCoeff,dite_eq_left h,dite_eq_left h2]
    congr 1
    apply Fin.ext
    simp only [Fin.val_rev]
    omega
  · rw [shiftedCoeff,shiftedCoeff,dite_eq_right h,dite_eq_right (mt guard.mpr h)]

theorem fixedSylvester_reverse {d e : Nat} (a : Fin (d+1)→R) (b : Fin (e+1)→R) :
    fixedSylvester (fun i=>a i.rev) (fun i=>b i.rev)=
      (fixedSylvester a b).submatrix (reverseRowBlocks d e) Fin.revPerm := by
  ext i j
  induction i using Fin.addCases with
  | left i =>
    simp only [Matrix.submatrix_apply,reverseRowBlocks_left,fixedSylvester,Fin.addCases_left,Fin.revPerm_apply]
    exact shiftedCoeff_reverse b i j (by omega)
  | right i =>
    simp only [Matrix.submatrix_apply,reverseRowBlocks_right,fixedSylvester,Fin.addCases_right,Fin.revPerm_apply]
    exact shiftedCoeff_reverse a i j (by omega)

/-- Zero transfers through the two simultaneous reciprocal permutations.
Only vanishing is needed; the determinant sign is immaterial. -/
theorem fixedResultant_zero_of_reverse {d e : Nat} (a : Fin (d+1)→R) (b : Fin (e+1)→R)
    (h : fixedResultant (fun i=>a i.rev) (fun i=>b i.rev)=0) : fixedResultant a b=0 := by
  unfold fixedResultant at h ⊢
  rw [fixedSylvester_reverse] at h
  change ((fixedSylvester a b).submatrix (reverseRowBlocks d e) id |>.submatrix id Fin.revPerm).det=0 at h
  rw [Matrix.det_permute',Matrix.det_permute] at h
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n:=d+e))) with c|c <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign (reverseRowBlocks d e)) with r|r <;>
    simpa [c,r] using h

theorem evalCoeffs_reverse_eq {n : Nat} (a : Fin (n+1)→R) (z : R) :
    evalCoeffs (fun i=>a i.rev) z=reciprocalEval a z := by
  unfold evalCoeffs reciprocalEval
  apply Fintype.sum_equiv Fin.revPerm
  intro i
  simp only [Fin.revPerm_apply,Fin.val_rev]
  rw [show n-(n+1-(i.val+1))=i.val by have := i.isLt; omega]

#print axioms fixedResultant_zero_of_reverse
#print axioms evalCoeffs_reverse_eq

end RKResearch.Certified.CoefficientResultant
end
