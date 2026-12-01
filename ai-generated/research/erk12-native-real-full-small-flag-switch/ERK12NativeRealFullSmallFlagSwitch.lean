module
public import ERK12NativeZeroReadSmallFlagProfile
public import ERK12NativeNonzeroReadSmallFlagProfile
public import ERK12NativeRealFixedAdjacentSigns
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial CardinalPair
open scoped Classical
noncomputable section

theorem real_fixed_lobatto_node_in_unit {t : ℝ}
    (root : originalLobattoClockD t=0) : 0<t ∧ t<1 := by
  obtain ⟨z,_,grid,cover⟩ := actual_real_lobatto_five_grid
  obtain ⟨i,rfl⟩ := (cover t).mp root
  exact ⟨(grid i).1,(grid i).2.1⟩

/-- The two endpoint profiles have opposite signs of the same
two-coordinate product: zero gives a monomial, one gives
the alternating fixed Jacobi derivative. -/
theorem real_fixed_full_support_small_flag_pair
    {M : Finset ℝ} (five : M.card=5)
    (model : ∀ x ∈ M,originalLobattoClockD x=0)
    {a : ℝ} {z : ℝ→ℝ} {s : ℕ} (hs : 1 ≤ s ∧ s ≤ 2)
    (nz : ∀ x ∈ M,z x ≠ 0) (F : AnchoredDerivativeFamily M a z s)
    {x y : ℝ} (xm : x ∈ M) (ym : y ∈ M)
    (dx : 0<(fixedCompletionD (K:=ℝ)).derivative.eval x)
    (dy : (fixedCompletionD (K:=ℝ)).derivative.eval y<0) :
    (a=0 ∧ 0<z x*z y) ∨ (a=1 ∧ z x*z y<0) := by
  let D := fixedCompletionD (K:=ℝ)
  have root (x : ℝ) (xm : x ∈ M) : D.eval x=0 :=
    (fixed_completion_D_is_original_root x).mpr (model x xm)
  have unit (x : ℝ) (xm : x ∈ M) : 0<x ∧ x<1 :=
    real_fixed_lobatto_node_in_unit (model x xm)
  have off (x : ℝ) (xm : x ∈ M) : x ≠ 0 ∧ x ≠ 1 :=
    ⟨ne_of_gt (unit x xm).1,ne_of_lt (unit x xm).2⟩
  by_cases van : ∀ j : ℕ,j<s → (F.liftPoly ((X:ℝ[X])^j)).coeff 4=0
  · obtain ⟨a0,k,k0,j,_,_,val⟩ := zero_read_small_scalar_flag_profile five D
      fixed_completion_D_monic fixed_completion_D_degree root hs
      (fun x hx=>⟨(off x hx).1,nz x hx⟩) F van
    have pos : 0<k^2*(x^j*y^j) := mul_pos (sq_pos_of_ne_zero k0)
      (mul_pos (pow_pos (unit x xm).1 _) (pow_pos (unit y ym).1 _))
    refine Or.inl ⟨a0,?_⟩
    rw [val x xm,val y ym]
    convert pos using 1 <;> ring
  · obtain ⟨i,bad⟩ := not_forall.mp van
    have ilt : i<s := by by_contra no; exact bad (fun h=>(no h).elim)
    have active : (F.liftPoly ((X:ℝ[X])^i)).coeff 4≠0 := fun h=>bad (fun _=>h)
    obtain ⟨a1,R,_,reads,k,k0,n,_,shape⟩ := nonzero_read_small_scalar_flag_profile five D
      fixed_completion_D_monic fixed_completion_D_degree root off
      (fun x h=>fixed_completion_D_simple x (root x h))
      (fun x h=>fixed_completion_Jacobi_read x (root x h)) hs nz F i ilt active
    refine Or.inr ⟨a1,?_⟩
    have dpos : 0<(1-x)^2*(1-y)^2 := mul_pos
      (pow_pos (sub_pos.mpr (unit x xm).2) _) (pow_pos (sub_pos.mpr (unit y ym).2) _)
    have npos : 0<k^2*((x-1)*(y-1))^n := mul_pos (sq_pos_of_ne_zero k0)
      (pow_pos (mul_pos_of_neg_of_neg (sub_neg.mpr (unit x xm).2)
        (sub_neg.mpr (unit y ym).2)) _)
    have adj : ((1-x)^2*(1-y)^2)*(R.eval x*R.eval y)=k^2*((x-1)*(y-1))^n := by
      calc
        _ = ((1-x)^2*R.eval x)*((1-y)^2*R.eval y) := by ring
        _ = _ := by rw [shape x xm,shape y ym,mul_pow]; ring
    have rp : 0<R.eval x*R.eval y := (mul_pos_iff_of_pos_left dpos).mp (by rwa [adj])
    have paid : (R.eval x*R.eval y)*(z x*z y)=(x^2*D.derivative.eval x)*(y^2*D.derivative.eval y) := by
      calc
        _ = (R.eval x*z x)*(R.eval y*z y) := by ring
        _ = _ := by rw [reads x xm,reads y ym]
    by_contra nneg
    have nonneg : 0≤z x*z y := le_of_not_gt nneg
    have contradiction := mul_nonneg rp.le nonneg
    rw [paid] at contradiction
    exact (not_lt_of_ge contradiction) (mul_neg_of_pos_of_neg
      (mul_pos (pow_pos (unit x xm).1 _) dx)
      (mul_neg_of_pos_of_neg (pow_pos (unit y ym).1 _) dy))

/-- No two successive distinct full-support P2/P1 transitions
can occur on the actual real fixed grid. Both numerical
endpoint clocks are allowed in each transition. -/
theorem real_fixed_full_small_flag_switch_false
    {M : Finset ℝ} (five : M.card=5)
    (model : ∀ t : ℝ,t ∈ M ↔ originalLobattoClockD t=0)
    {a b : ℝ} (different : b ≠ a) {z : ℝ→ℝ} (nz : ∀ x ∈ M,z x ≠ 0)
    (F : AnchoredDerivativeFamily M a z 2)
    (G : AnchoredDerivativeFamily M b (fun x=>(x-a)*z x) 1) : False := by
  obtain ⟨x,y,xm,ym,xp,x1,yp,y1,dx,dy⟩ := real_fixed_lobatto_adjacent_derivative_signs M five model
  have first := real_fixed_full_support_small_flag_pair five (fun x h=>(model x).mp h)
    (by decide : 1 ≤ 2 ∧ 2 ≤ 2) nz F xm ym dx dy
  have firstEnd : a=0 ∨ a=1 := first.imp And.left And.left
  have nzNext (t : ℝ) (tm : t ∈ M) : (t-a)*z t≠0 := by
    have inside := real_fixed_lobatto_node_in_unit ((model t).mp tm)
    have off : t ≠ a := by
      rcases firstEnd with e|e
      · rw [e]; exact ne_of_gt inside.1
      · rw [e]; exact ne_of_lt inside.2
    exact mul_ne_zero (sub_ne_zero.mpr off) (nz t tm)
  have next := real_fixed_full_support_small_flag_pair five (fun x h=>(model x).mp h)
    (by decide : 1 ≤ 1 ∧ 1 ≤ 2) nzNext G xm ym dx dy
  have rep : ((x-a)*z x)*((y-a)*z y)=((x-a)*(y-a))*(z x*z y) := by ring
  rcases first with ⟨a0,pos⟩|⟨a1,neg⟩ <;> rcases next with ⟨b0,bp⟩|⟨b1,bn⟩
  · exact different (b0.trans a0.symm)
  · have hh : 0<(x-a)*(y-a) := by rw [a0,sub_zero,sub_zero]; exact mul_pos xp yp
    change ((x-a)*z x)*((y-a)*z y)<0 at bn
    rw [rep] at bn
    exact (not_lt_of_ge (mul_pos hh pos).le) bn
  · have hh : 0<(x-a)*(y-a) := by
      rw [a1]
      exact mul_pos_of_neg_of_neg (sub_neg.mpr x1) (sub_neg.mpr y1)
    change 0<((x-a)*z x)*((y-a)*z y) at bp
    rw [rep] at bp
    exact (not_lt_of_ge (mul_neg_of_pos_of_neg hh neg).le) bp
  · exact different (b1.trans a1.symm)

#print axioms real_fixed_full_support_small_flag_pair
#print axioms real_fixed_full_small_flag_switch_false
end
end RKResearch.Certified.Graded.ERK12
end
