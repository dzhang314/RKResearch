module

public import AuditSDIRK8ReflectionMoments
import AuditSDIRK8BasisRearFit
import Lean.Elab.Tactic.Omega

public section

namespace RKResearch.Certified.SDIRK8ACWordWitness

open ConstructorInternal
open IntegerPolyRootReplay.RationalResidue
open scoped Matrix

private theorem eval_middle_symmetric_of_corner {K : Type _} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0)
    (corner : ∀ i j : Fin 5, qEval (matAt selectedCorner i.val j.val) y =
      qEval (matAt selectedCorner j.val i.val) y) (i j : Fin 5) :
    qEval (matAt selectedMiddle i.val j.val) y =
      qEval (matAt selectedMiddle j.val i.val) y := by
  let U := evalMatrix y 5 5 selectedBasisInv
  let Q := evalMatrix y 5 5 selectedCorner
  let M := evalMatrix y 5 5 selectedMiddle
  have hQ : Qᵀ = Q := by
    ext a b
    rw [Matrix.transpose_apply]
    exact corner b a
  have hM : M = Uᵀ*(Q*U) := by
    simp only [M, U, Q, eval_mm root, eval_tr]
  have h : Mᵀ = M := by
    rw [hM]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hQ, Matrix.mul_assoc]
  exact congrArg (fun V : Matrix (Fin 5) (Fin 5) K => V j i) h

/-- Weighted reflected symmetry of the actual normalized physical entries.
The clipped rear reads and the stored weight reciprocals suffice once the
corner is symmetric; the basis inverse is not used as an inverse. -/
theorem eval_selected_weighted_entry_reflected_of_corner
    {K : Type _} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0)
    (corner : ∀ i j : Fin 5, qEval (matAt selectedCorner i.val j.val) y =
      qEval (matAt selectedCorner j.val i.val) y) (i j : Fin 10) :
    qEval (rawWeightOf tableau i) y * qEval (rawBOf tableau i j) y =
      qEval (rawWeightOf tableau j) y * qEval (rawBOf tableau j.rev i.rev) y := by
  let w (a : Fin 10) := qEval (rawWeightOf tableau a) y
  let u (a : Fin 10) := qEval (vecAt inverseWeightResidues a.val) y
  let B (a b : Fin 10) := qEval (rawBOf tableau a b) y
  let N (a b : Fin 10) := B a b - (if a = b then 1 else 0)
  have wrev (a : Fin 10) : w a.rev = w a :=
    congrArg (fun q : QP => qEval q y) (raw_selected_weight_reflected a)
  have wu (a : Fin 10) : w a*u a = 1 :=
    eval_constructor_weight_mul_inverseWeight root a
  have wurev (a : Fin 10) : w a*u a.rev = 1 := by
    rw [← wrev a, wu]
  have revVal (a : Fin 10) : a.rev.val = 9-a.val := by
    simp only [Fin.val_rev, Nat.add_comm a.val 1, Nat.sub_add_eq]
  have revTwice (a : Fin 10) : 9-a.rev.val = a.val := by
    simpa only [Fin.rev_rev] using (revVal a.rev).symm
  have tail_of_head (a : Fin 10) (ha : a.val < 5) : 5 ≤ a.rev.val := by
    rw [revVal a]
    omega
  have head_of_tail (a : Fin 10) (ha : 5 ≤ a.val) : a.rev.val < 5 := by
    rw [revVal a]
    omega
  have upper (a b : Fin 10) (hab : a.val ≤ b.val) : N a b = 0 := by
    have hz : qEval ([] : QP) y = 0 := rfl
    exact (eval_rawB_sub_identity y a b).trans
      ((congrArg (fun q : QP => qEval q y) (strictLower_upper_empty a b hab)).trans hz)
  have front (a b : Fin 10) (ha : a.val < 5) (hab : b.val < a.val) :
      N a b = qEval (matAt selectedPrefix a.val b.val) y := by
    change qEval (rawBOf tableau a b) y - (if a = b then 1 else 0) = _
    rw [eval_rawB_sub_identity]
    apply congrArg (fun q : QP => qEval q y)
    simp only [tableau, matAt_mat a.isLt b.isLt, ite_eq_right (Nat.not_le.mpr hab), ite_eq_left ha]
  have head (a b : Fin 10) (ha : a.val < 5) (hab : b.val < a.val) :
      w a*N a b = w b*N b.rev a.rev := by
    have hb := hab.trans ha
    have hc : a.rev.val-5 < 5 := by
      have h := a.rev.isLt
      omega
    have hj : 4-(a.rev.val-5) = a.val := by
      rw [revVal a]
      omega
    have cross : qEval (matAt selectedCross b.val (a.rev.val-5)) y =
        w a*qEval (matAt selectedPrefix a.val b.val) y := by
      change _ = qEval (vecAt tableau.weights a.val) y *
        qEval (matAt selectedPrefix a.val b.val) y
      rw [selectedCross, matAt_mat hb hc, qmul, eval_mulQ root, hj]
    have rear : N b.rev a.rev =
        u b.rev*qEval (matAt selectedCross (9-b.rev.val) (a.rev.val-5)) y :=
      eval_tableau_rear_right root b.rev a.rev (tail_of_head b hb) (tail_of_head a ha)
    rw [front a b ha hab, rear, revTwice b, ← mul_assoc, wurev b, one_mul, cross]
  have mixed (a b : Fin 10) (ha : 5 ≤ a.val) (hb : b.val < 5) :
      w a*N a b = w b*N b.rev a.rev := by
    have hleft : N a b = u a*qEval (matAt selectedMiddle a.rev.val b.val) y := by
      rw [revVal a]
      exact eval_tableau_rear_left root a b ha hb
    have hright : N b.rev a.rev = u b.rev*qEval (matAt selectedMiddle b.val a.rev.val) y := by
      rw [← revTwice b]
      exact eval_tableau_rear_left root b.rev a.rev (tail_of_head b hb) (head_of_tail a ha)
    simp only [hleft, hright, ← mul_assoc, wu, wurev, one_mul]
    exact eval_middle_symmetric_of_corner root corner
      ⟨a.rev.val, head_of_tail a ha⟩ ⟨b.val, hb⟩
  have skew (a b : Fin 10) : w a*N a b = w b*N b.rev a.rev := by
    by_cases hab : a.val ≤ b.val
    · have h : b.rev.val ≤ a.rev.val := by
        rw [revVal a, revVal b]
        omega
      simp only [upper a b hab, upper b.rev a.rev h, mul_zero]
    · have hba : b.val < a.val := Nat.lt_of_not_ge hab
      by_cases ha : a.val < 5
      · exact head a b ha hba
      · have ha' := Nat.le_of_not_gt ha
        by_cases hb : b.val < 5
        · exact mixed a b ha' hb
        · have hr : a.rev.val < b.rev.val := by
            have ht := a.isLt
            rw [revVal a, revVal b]
            omega
          simpa only [Fin.rev_rev, wrev] using
            (head b.rev a.rev (head_of_tail b (Nat.le_of_not_gt hb)) hr).symm
  change w i*B i j = w j*B j.rev i.rev
  by_cases he : i = j
  · subst j
    have h : w i*B i i-w i = w i*B i.rev i.rev-w i := by
      simpa [N, mul_sub] using skew i i
    simpa only [sub_add_cancel] using congrArg (fun a : K => a + w i) h
  · have hr : j.rev ≠ i.rev := fun h => he (Fin.rev_injective h).symm
    simpa only [N, ite_eq_right he, ite_eq_right hr, sub_zero] using skew i j

end RKResearch.Certified.SDIRK8ACWordWitness
