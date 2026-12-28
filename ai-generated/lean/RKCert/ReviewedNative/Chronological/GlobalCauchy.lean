module
public import RKCert.ReviewedNative.Chronological.GroupWeights
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section
namespace RKResearch.Certified.Graded.Chronological
open Module Matrix
open scoped Classical
noncomputable section
variable {K F : Type*} [Field K] [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {n : ℕ}

/-- The three sums on a single run partition use the same terms. -/
theorem ScheduledBlock.three_sums {D V : ℕ→Submodule K (Fin n→K)} {a e g G T q M : ℕ}
    (B : ScheduledBlock F D V a e g G T q M) (u j s : ℕ) (H : F)
    (hs : 0 < s) (hH : 0 < H) :
    0≤H*B.ratioSum u j ∧ 0≤B.Uraw u j s H ∧
      ((B.Y u j:F)/(s:F))^2≤(H*B.ratioSum u j)*(B.Uraw u j s H) := by
  let R := runStarts B.cells (fun k=>B.fee u k≤1)
  let y := fun i=>(runNumerator D V (a+B.cuts.cut i) (a+B.cuts.cut (runEnd B.cells (fun k=>B.fee u k≤1) i)) g j (g+G):F)
  let κ := fun i=>(runDenominator D V (a+B.cuts.cut i) (a+B.cuts.cut (runEnd B.cells (fun k=>B.fee u k≤1) i)) g j (g+G):F)
  have hy (i : ℕ) : 0≤y i := Nat.cast_nonneg _
  have hk (i : ℕ) : 0<κ i := Nat.cast_pos.mpr (runDenominator_pos D V _ _ _ _ _)
  have hp : 0<(s:F) := Nat.cast_pos.mpr hs
  have hc := three_sum_cauchy R y (fun _=>(s:F)) (fun _=>H) κ
    (fun i _=>hy i) (fun _ _=>hp) (fun _ _=>hH) (fun i _=>hk i)
  have hY : (B.Y u j:F)/(s:F)=∑ i∈R,y i/(s:F) := by
    simp only [ScheduledBlock.Y,Nat.cast_sum,y,R,div_eq_mul_inv,Finset.sum_mul]
  have hP : H*B.ratioSum u j=∑ i∈R,H*y i/κ i := by
    simp only [ScheduledBlock.ratioSum,R,y,κ,Finset.mul_sum,div_eq_mul_inv,mul_assoc]
  have hU : B.Uraw u j s H=∑ i∈R,y i*κ i/((s:F)^2*H) := rfl
  rw [hY,hP,hU]
  exact ⟨Finset.sum_nonneg (fun i _=>div_nonneg (mul_nonneg hH.le (hy i)) (hk i).le),
    Finset.sum_nonneg (fun i _=>div_nonneg (mul_nonneg (hy i) (hk i).le) (mul_nonneg (sq_nonneg _) hH.le)),hc⟩

/-- A finite sum of triples satisfying the Cauchy inequality again satisfies it. -/
theorem three_sums_sum {ι : Type*} (R : Finset ι) (Y P U : ι→F)
    (h : ∀ i∈R,0≤P i ∧ 0≤U i ∧ (Y i)^2≤P i*U i) :
    0≤(∑ i∈R,P i) ∧ 0≤(∑ i∈R,U i) ∧ (∑ i∈R,Y i)^2≤(∑ i∈R,P i)*(∑ i∈R,U i) := by
  exact ⟨Finset.sum_nonneg (fun i hi=>(h i hi).1),Finset.sum_nonneg (fun i hi=>(h i hi).2.1),
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul R (fun i hi=>(h i hi).1) (fun i hi=>(h i hi).2.1) (fun i hi=>(h i hi).2.2)⟩

/-- The actual scheduled group is a sum over the same windows, grades, blocks and runs. -/
theorem ScheduledGroup.three_sums {D V : ℕ→Submodule K (Fin n→K)} {g h s : ℕ}
    (Q : ScheduledGroup F D V g h s) (H : Fin Q.blocks→F) (hs : 0<s)
    (hH : ∀ k,0<H k) :
    0≤Q.Praw H ∧ 0≤Q.Uraw H ∧ ((Q.Yraw:F)/(s:F))^2≤Q.Praw H*Q.Uraw H := by
  let Y := fun u j k=>((Q.block k).Y u (g+j):F)/(s:F)
  let P := fun u j k=>H k*(Q.block k).ratioSum u (g+j)
  let U := fun u j k=>(Q.block k).Uraw u (g+j) s (H k)
  have h' (u j : ℕ) := three_sums_sum Finset.univ (Y u j) (P u j) (U u j)
    (fun k _=>(Q.block k).three_sums u (g+j) s (H k) hs (hH k))
  have h'' (u : ℕ) := three_sums_sum (Finset.range (scaleGroup h))
    (fun j=>∑ k,Y u j k) (fun j=>∑ k,P u j k) (fun j=>∑ k,U u j k) (fun j _=>h' u j)
  have hc := three_sums_sum (Finset.range (scaleWindows h))
    (fun u=>∑ j∈Finset.range (scaleGroup h),∑ k,Y u j k)
    (fun u=>∑ j∈Finset.range (scaleGroup h),∑ k,P u j k)
    (fun u=>∑ j∈Finset.range (scaleGroup h),∑ k,U u j k) (fun u _=>h'' u)
  simpa only [Y,P,U,ScheduledGroup.Yraw,ScheduledGroup.Praw,ScheduledGroup.Uraw,Nat.cast_sum,div_eq_mul_inv,← Finset.sum_mul] using hc

/-- Dividing all three totals by the same positive averaging factor preserves Cauchy. -/
theorem three_sums_average (Y P U q : F) (hq : 0<q)
    (h : 0≤P ∧ 0≤U ∧ Y^2≤P*U) :
    0≤P/q ∧ 0≤U/q ∧ (Y/q)^2≤(P/q)*(U/q) := by
  refine ⟨div_nonneg h.1 hq.le,div_nonneg h.2.1 hq.le,?_⟩
  rw [div_pow,div_mul_div_comm,← pow_two]
  exact div_le_div_of_nonneg_right h.2.2 (sq_nonneg _)

end
end RKResearch.Certified.Graded.Chronological
