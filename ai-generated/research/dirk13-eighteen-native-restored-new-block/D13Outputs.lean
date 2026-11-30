module

public import D13BarycentricPay
public import RKCert.ReviewedNative.DIRK13HermitePhysical

@[expose] public section

namespace RKResearch.Certified.Graded.DIRK13Density

open RKResearch Polynomial D13RationalRoot
open scoped Polynomial Matrix BigOperators
open DualMoment11.Jacobi (primitive derivative_sub_const)
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def oldOutput (x : V8) (r : Fin 4→ℝ) (i : Fin 8) : ℝ :=
  let w := cardWeight (actualNodes x r)
  if i=0 then w 1 else if i=5 then w 10 else if i=7 then w 11 else 0

def fullOutput (x : V8) (r : Fin 4→ℝ) : Sum (Fin 8) (Fin 10)→ℝ :=
  Sum.elim (oldOutput x r) (newWeight x r)

def fullClocks (x : V8) (r : Fin 4→ℝ) (c0 : Fin 8→ℝ) : Sum (Fin 8) (Fin 10)→ℝ :=
  Sum.elim c0 (newC x r)

theorem old_weight_support (x : V8) (r : Fin 4→ℝ) (i : Fin 8)
    (s : ¬DIRK13Hermite.copies 0 5 7 i) : oldOutput x r i=0 := by
  have a : i≠0 := fun e=>s (.inl e)
  have b : i≠5 := fun e=>s (.inr (.inl e))
  have c : i≠7 := fun e=>s (.inr (.inr e))
  simp [oldOutput,a,b,c]

theorem old_weight_live (x : V8) (S : SelectedRoot x) {r : Fin 4→ℝ} (R : DensityRoots x r)
    (i : Fin 8) (hi : DIRK13Hermite.copies 0 5 7 i) : oldOutput x r i≠0 := by
  have W := actual_cardinal_nonzero x S.inBox (density_roots_tight x S.inBox R)
  rcases hi with e|e|e <;> subst i
  · simpa [oldOutput] using W 1
  · simpa [oldOutput] using W 10
  · simpa [oldOutput] using W 11

theorem output_regroup (x : V8) (r : Fin 4→ℝ) (c0 : Fin 8→ℝ)
    (zero : c0 0=0) (a : c0 5=oldCopyA r) (b : c0 7=oldCopyB r) (f : ℝ→ℝ) :
    (∑ i : Sum (Fin 8) (Fin 10),fullOutput x r i*f (fullClocks x r c0 i)) =
      ∑ i : Fin 12,cardWeight (actualNodes x r) i*f (1-actualNodes x r i) := by
  have E1 : actualNodes x r 1=1 := rfl
  have E10 : actualNodes x r 10=r 2 := rfl
  have E11 : actualNodes x r 11=r 3 := rfl
  simp only [Fintype.sum_sum_type,fullOutput,fullClocks,Sum.elim_inl,Sum.elim_inr]
  norm_num [Fin.sum_univ_succ,oldOutput,newWeight,newC,newX,newSlot,zero,a,b,E1,E10,E11,
    oldCopyA,oldCopyB] <;> ring

private theorem reflected_degree (j : Nat) : ((1-X)^j:P).natDegree≤j := by
  have e : (1-X:P).natDegree≤1 := by
    simpa only [max_self] using natDegree_sub_le_of_le
      (show (1:P).natDegree≤1 by simp) (show (X:P).natDegree≤1 by simp)
  simpa only [mul_one] using natDegree_pow_le_of_le j e

theorem output_both (x : V8) (r : Fin 4→ℝ) (c0 : Fin 8→ℝ)
    (zero : c0 0=0) (a : c0 5=oldCopyA r) (b : c0 7=oldCopyB r)
    (pure : ∀ p : P,p.natDegree≤12 →
      quad (cardWeight (actualNodes x r)) (actualNodes x r) p=integral01 p)
    (bad : 14*quad (cardWeight (actualNodes x r)) (actualNodes x r) ((1-X)^13)<1) :
    HasQuadratureOrder 13 (fullOutput x r) (fullClocks x r c0) ∧
      (14:ℝ)*row (fullOutput x r) ((fullClocks x r c0)^13)<1 := by
  have e (j : Nat) : row (fullOutput x r) ((fullClocks x r c0)^j) =
    quad (cardWeight (actualNodes x r)) (actualNodes x r) ((1-X)^j) := by
    simp only [row_apply,dotProduct,Pi.pow_apply,quad_apply,eval_pow,eval_sub,eval_one,eval_X]
    exact output_regroup x r c0 zero a b (fun c=>c^j)
  refine ⟨?_,?_⟩
  · intro j hj
    have d := pure ((1-X)^j) ((reflected_degree j).trans (by omega))
    rw [integral01_reflected] at d
    change ((j+1:ℕ):ℝ)*row (fullOutput x r) ((fullClocks x r c0)^j)=1
    rw [e j,d,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j))]
  · rw [e 13]
    exact bad

def restorePoly (r : Fin 4→ℝ) : P := (actualB r)^2
def restoreSource (r : Fin 4→ℝ) : P := (restorePoly r).derivative

theorem restorePrim_eq (r : Fin 4→ℝ) : primitive (restoreSource r)=restorePoly r := by
  rw [restoreSource,derivative_sub_const]
  simp [restorePoly,actualB,DIRK13Hermite.copyHull]

theorem restorePoly_degree (r : Fin 4→ℝ) : (restorePoly r).natDegree≤6 :=
  natDegree_pow_le.trans (by
    simp only [restorePoly,actualB,DIRK13Hermite.hull_degree]; decide)

theorem restoreSource_degree (r : Fin 4→ℝ) : (restoreSource r).natDegree≤5 :=
  (natDegree_derivative_le _).trans (by have d := restorePoly_degree r; omega)

private theorem restore_both_at (r : Fin 4→ℝ) (c : ℝ) (e : (actualB r).eval c=0) :
    (restorePoly r).eval c=0 ∧ (restoreSource r).eval c=0 := by
  simp [restoreSource,restorePoly,derivative_pow,e]

theorem restore_at_zero (r : Fin 4→ℝ) :
    (restorePoly r).eval 0=0 ∧ (restoreSource r).eval 0=0 :=
  restore_both_at r 0 (by simp [actualB,DIRK13Hermite.copyHull])
theorem restore_at_a (r : Fin 4→ℝ) :
    (restorePoly r).eval (oldCopyA r)=0 ∧ (restoreSource r).eval (oldCopyA r)=0 :=
  restore_both_at r _ (by simp [actualB,DIRK13Hermite.copyHull])
theorem restore_at_b (r : Fin 4→ℝ) :
    (restorePoly r).eval (oldCopyB r)=0 ∧ (restoreSource r).eval (oldCopyB r)=0 :=
  restore_both_at r _ (by simp [actualB,DIRK13Hermite.copyHull])

theorem restore_literal_nonzero (x : V8) (hx : InRootBox x) {r : Fin 4→ℝ} (R : DensityRoots x r) :
    DIRK13Hermite.ev (newC x r) (restoreSource r) (Fin.last 9)≠0 := by
  have f : newC x r (Fin.last 9)=firstNew r := rfl
  have g : (restoreSource r).eval (firstNew r) =
    restoreSigma (oldCopyA r) (oldCopyB r) (firstNew r) := by
    simp only [restoreSource,restorePoly,actualB,restoreSigma,DIRK13Hermite.copyHull,map_zero,
      sub_zero,derivative_pow,derivative_mul,derivative_sub,derivative_X,derivative_C,mul_zero,
      zero_mul,sub_zero,zero_add,eval_add,eval_mul,eval_sub,eval_X,eval_C,eval_pow,eval_one,
      Nat.reduceSub,Nat.cast_ofNat]
    ring
  rw [DIRK13Hermite.ev_fun,f,g]
  exact (actual_restore_denom (density_roots_tight x hx R)).ne'

#print axioms output_regroup
#print axioms output_both
#print axioms restore_literal_nonzero

end
end RKResearch.Certified.Graded.DIRK13Density
