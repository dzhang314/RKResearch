module

public import RealRoot

@[expose] public section
open Finset
namespace ERKShort
noncomputable def narrowR : ℝ := radiusR/2^32
theorem narrow_pos : 0<narrowR := div_pos radius_pos (by norm_num)
theorem narrow_le : narrowR≤radiusR := by
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2^32)).2
  nlinarith only [radius_pos]
theorem narrow_budget (i : Fin 8) : (off i.val:ℝ)/(U:ℝ)≤narrowR/2 := by
  have q:=every_norm i.val i.isLt
  have h : 2^33*off i.val≤rad.natAbs := by omega
  have hr : (2:ℝ)^33*off i.val≤(rad.natAbs:ℝ) := by exact_mod_cast h
  have rr : (rad.natAbs:ℝ)=(rad:ℝ) := by norm_num [rad]
  rw [rr] at hr
  calc (off i.val:ℝ)/(U:ℝ) ≤ ((rad:ℝ)/2^33)/U := by
        apply (div_le_div_iff_of_pos_right Box.u_pos).2
        apply (le_div_iff₀ (by norm_num : (0:ℝ)<2^33)).2
        simpa only [mul_comm] using hr
       _ = narrowR/2 := by unfold narrowR radiusR; ring
theorem raw_center_component (i : Fin 8) : |pre (residual origin) i|≤(off i.val:ℝ)/(U:ℝ) := by
  have hz:=ball_adm (Metric.mem_closedBall_self radius_pos.le)
  let f (j : Nat) := (Box.point ((shortM[i.val]!)[j]!)).mul (logged (shortOut[j]!)).pt
  let s (j : Nat) := pm i (varIx j)*residual origin (varIx j)
  have hb : (dot8 f).bound (∑ j : Fin 8,s j.val) := by
    apply dot_bound; intro j hj
    let jf : Fin 8 := ⟨j,hj⟩
    have v : varIx j=jf := Fin.ext (Nat.mod_eq_of_lt hj)
    have act:=(true_registers origin origin hz hz _ (out_good jf)).1
    simp only [f,s,v,pm,residual,jf]
    exact Box.bound_mul (Box.bound_point _) act
  have hc : (∑ j : Fin 8,s j.val)=pre (residual origin) i := by simp [s,pre]
  rw [hc] at hb
  exact abs_bound hb

theorem isolated_real_root_narrow :
    ∃! x : V8, x∈Metric.closedBall origin narrowR ∧ residual x=0 := by
  apply ERKContraction.unique_root_of_preconditioned_ball residual pre pre_inj origin narrowR narrow_pos
  · apply (dist_pi_le_iff (div_nonneg narrow_pos.le (by norm_num) : 0≤narrowR/2)).2
    intro j;rw [Real.dist_eq]
    simpa only [Pi.sub_apply,sub_sub_cancel_left,abs_neg] using (raw_center_component j).trans (narrow_budget j)
  · intro x hx y hy
    have cert (i : Fin 8) : ∃ d : V8, (∀ j : Fin 8,((logged (shortOut[i.val]!)).jb.d[j.val]!).bound (d j)) ∧
        residual x i-residual y i=∑ j,d j*(x j-y j) := by
      have sc:=(true_registers x y (ball_adm (Metric.closedBall_subset_closedBall narrow_le hx)) (ball_adm (Metric.closedBall_subset_closedBall narrow_le hy)) _ (out_good i)).2
      exact sc.2.2.2
    choose D tight eqn using cert
    apply (dist_pi_le_iff (by positivity : 0≤(1/2:ℝ)*dist x y)).2
    intro i
    rw [Real.dist_eq,difference_identity eqn]
    calc |∑ j,diff D i j*(x j-y j)|≤∑ j,|diff D i j*(x j-y j)| := Finset.abs_sum_le_sum_abs _ _
         _ ≤ ∑ j,|diff D i j| * dist x y := by
              apply Finset.sum_le_sum;intro j _;rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (by simpa only [Real.dist_eq] using dist_le_pi_dist x y j) (abs_nonneg _)
         _ = (∑ j,|diff D i j|)*dist x y := (Finset.sum_mul ..).symm
         _ ≤ (1/2:ℝ)*dist x y := mul_le_mul_of_nonneg_right (row_norm D tight i) dist_nonneg

noncomputable def rootPoint : V8 := Classical.choose isolated_real_root_narrow
theorem rootPoint_spec : rootPoint∈Metric.closedBall origin narrowR ∧ residual rootPoint=0 :=
  (Classical.choose_spec isolated_real_root_narrow).1
theorem exact_narrow_radius : narrowR=(1:ℝ)/2^122 := by norm_num [narrowR,radiusR,rad,U]
#print axioms rootPoint_spec
end ERKShort
