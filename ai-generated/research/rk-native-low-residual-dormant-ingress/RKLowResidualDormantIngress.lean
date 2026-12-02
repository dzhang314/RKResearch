module

public import RKFormalPrimitiveMarkKernel
public import RKCert.ReviewedNative.ReverseFlag

@[expose] public section

/-! # A low polynomial residual fit earns a nonorigin dormant site -/
namespace RKResearch.Certified.Graded.Reverse
open RKResearch Polynomial NativeMoments
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {s p : ℕ} {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K}

/-- A paid, nonzero quadratic scalar trace with affine residual
profile forces a physically nonorigin nonzero ordinary weight with
zero first residual. No distinct abscissae or real sign arguments
are needed: one ordinary clock mark kills the physical origin. -/
theorem exists_nonorigin_dormant_of_low_residual_profile
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder p A b) (pay : 12≤p)
    {P H : K[X]} (pd : P.natDegree≤2) (hd : H.natDegree≤1) (pn : P≠0)
    (profile : ∀ i,firstSeed A b i≠0 →
      b i*P.eval (nodes A i)=firstSeed A b i*H.eval (nodes A i)) :
    ∃ i : Fin (s+1), i≠0 ∧ b i≠0 ∧ firstSeed A b i=0 := by
  classical
  by_contra absent
  have c0 : nodes A (0:Fin (s+1))=0 := by
    change (∑ i : Fin (s+1),A 0 i*1)=0
    exact Finset.sum_eq_zero (fun i _=>by rw [strict _ _ (Fin.zero_le _),zero_mul])
  have quiet (i : Fin (s+1)) (i0 : i≠0) (g0 : firstSeed A b i=0) : b i=0 := by
    by_contra bn
    exact absent ⟨i,i0,bn,g0⟩
  apply pn
  apply primitive_shifted_marks_detect_at pd (z:=1) one_ne_zero 1
  intro k
  let m := 1+k.val
  change (primitive (X^m*P)).eval 1=0
  have hn : 1≤m ∧ m≤3 := by have := k.isLt; dsimp [m]; omega
  have dd (R : K[X]) (e : ℕ) (d : R.natDegree≤e) :
      (X^m*R).natDegree≤m+e :=
    natDegree_mul_le_of_le (by rw [natDegree_X_pow]) d
  have rhs : evalNodes A (X^m*H)∈treeSpace A 10 := by
    apply evalNodes_mem_treeSpace
    exact (dd H 1 hd).trans (by omega)
  have right := mem_annih.mp (reflectedStageRow_annih ho 10 0 (by omega)) _ rhs
  change row (firstSeed A b) (evalNodes A (X^m*H))=0 at right
  have left : row b (evalNodes A (X^m*P))=(primitive (X^m*P)).eval 1 := by
    have z := probe_evalNodes ho (X^m*P) 0 (by have := dd P 2 pd; omega)
    simpa only [probe,pow_zero,mul_one,one_mul] using z
  have both : row b (evalNodes A (X^m*P))=row (firstSeed A b) (evalNodes A (X^m*H)) := by
    simp only [row_apply,dotProduct,evalNodes_apply,eval_mul,eval_pow,eval_X]
    apply Finset.sum_congr rfl
    intro i _
    by_cases g0 : firstSeed A b i=0
    · rw [g0,zero_mul]
      by_cases i0 : i=0
      · subst i
        have pos : m≠0 := by omega
        rw [c0,zero_pow pos,zero_mul,mul_zero]
      · rw [quiet i i0 g0,zero_mul]
    · calc
        b i*((nodes A i)^m*P.eval (nodes A i)) =
            (nodes A i)^m*(b i*P.eval (nodes A i)) := mul_left_comm _ _ _
        _ = (nodes A i)^m*(firstSeed A b i*H.eval (nodes A i)) := by rw [profile i g0]
        _ = firstSeed A b i*((nodes A i)^m*H.eval (nodes A i)) := mul_left_comm _ _ _
  exact left.symm.trans (both.trans right)

#print axioms exists_nonorigin_dormant_of_low_residual_profile

end
end RKResearch.Certified.Graded.Reverse
