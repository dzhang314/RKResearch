module

public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace ERKContraction
open Set Metric Function
open scoped NNReal

/-- An exact closed-ball preconditioned residual certificate, formulated without
differentiability. Divided-difference Lipschitz enclosures are sufficient. -/
theorem unique_root_of_preconditioned_ball {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (F : E→E) (M : E→+E) (inj : Function.Injective M) (z : E) (r : ℝ) (hr : 0<r)
    (off : dist (z-M (F z)) z ≤ r/2)
    (lip : ∀ x ∈ closedBall z r, ∀ y ∈ closedBall z r,
      dist (x-M (F x)) (y-M (F y)) ≤ (1/2:ℝ)*dist x y) :
    ∃! x, x ∈ closedBall z r ∧ F x=0 := by
  let g := fun x => x-M (F x)
  let B := closedBall z r
  have hz : z ∈ B := Metric.mem_closedBall_self hr.le
  have keep : MapsTo g B B := by
    intro x hx
    have hxl := lip x hx z hz
    have hxv := Metric.mem_closedBall.mp hx
    apply Metric.mem_closedBall.mpr
    calc dist (g x) z ≤ dist (g x) (g z) + dist (g z) z := dist_triangle _ _ _
         _ ≤ r := by change dist (x-M (F x)) (z-M (F z))+dist (z-M (F z)) z ≤ r; linarith
  have ctr : ContractingWith (1/2 : ℝ≥0) (keep.restrict g B B) := by
    constructor
    · norm_num
    · apply LipschitzWith.of_dist_le_mul
      intro x y
      exact_mod_cast lip (x:E) x.property (y:E) y.property
  obtain ⟨x,hx,fx,-⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete keep ctr hz (edist_ne_top _ _)
  have root : F x=0 := by
    have h : x-M (F x)=x := fx
    have hm : M (F x)=0 := sub_eq_self.mp h
    exact inj (hm.trans M.map_zero.symm)
  refine ⟨x,⟨hx,root⟩,?_⟩
  rintro y ⟨hy,fy⟩
  have hh := lip y hy x hx
  rw [fy,root,M.map_zero,sub_zero,sub_zero] at hh
  exact dist_eq_zero.mp (by linarith [dist_nonneg (x:=y) (y:=x)])
#print axioms unique_root_of_preconditioned_ball
end ERKContraction
