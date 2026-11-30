module

public import Evaluation
public import MatrixSound
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Field.Basic

@[expose] public section
open Finset
namespace ERKShort
noncomputable def radiusR : ℝ := (rad:ℝ)/U
theorem radius_pos : 0<radiusR := by
  have hr : (0:ℝ)<(rad:ℝ) := by exact_mod_cast (show (0:Int)<rad by decide)
  exact div_pos hr Box.u_pos

@[simp] theorem vi_val (j : Fin 8) : varIx j.val=j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
theorem out_good (j : Fin 8) : shortOut[j.val]!<1304 := by
  have h : (List.finRange 8).all (fun i => decide (shortOut[i.val]!<1304))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h j (List.mem_finRange j))

theorem ball_adm {x : V8} (hx : x∈Metric.closedBall origin radiusR) : adm x := by
  intro j
  have h := (dist_le_pi_dist x origin j).trans (Metric.mem_closedBall.mp hx)
  rw [Real.dist_eq] at h
  have h1:=abs_le.mp h
  unfold radiusR at h1
  have lx:= (le_div_iff₀ Box.u_pos).mp (show -(x j-origin j)≤(rad:ℝ)/U by linarith [h1.1])
  have ux:= (le_div_iff₀ Box.u_pos).mp h1.2
  have oe : origin j*(U:ℝ)=(shortCenter[j.val]!:ℝ) := by simp [origin,ne_of_gt Box.u_pos]
  simp only [variableJ,if_true,Box.bound,Int.cast_sub,Int.cast_add]
  constructor <;> nlinarith only [lx,ux,oe]

theorem budget (i : Fin 8) :
    (off i.val:ℝ)/(U:ℝ)≤radiusR/2 ∧ (lip i.val:ℝ)/(U:ℝ)≤1/2 := by
  have h:=every_norm i.val i.isLt
  have h1 : 2*off i.val≤rad.natAbs := by omega
  have h2 : 2*lip i.val≤U.natAbs := by omega
  have hx : (2:ℝ)*off i.val≤(rad.natAbs:ℝ) := by exact_mod_cast h1
  have hy : (2:ℝ)*lip i.val≤(U.natAbs:ℝ) := by exact_mod_cast h2
  have nr : (rad.natAbs:ℝ)=(rad:ℝ) := by norm_num [rad]
  have nu : (U.natAbs:ℝ)=(U:ℝ) := by norm_num [U]
  rw [nr] at hx;rw [nu] at hy
  unfold radiusR
  constructor
  · apply (div_le_iff₀ Box.u_pos).2
    have q : ((rad:ℝ)/U/2)*U=(rad:ℝ)/2 := by field_simp [ne_of_gt Box.u_pos]
    rw [q]; linarith
  · apply (div_le_iff₀ Box.u_pos).2; linarith

theorem center_component (i : Fin 8) : |pre (residual origin) i|≤radiusR/2 := by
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
  exact (abs_bound hb).trans (budget i).1

noncomputable def diff (D : Fin 8→Fin 8→ℝ) (i j : Fin 8) : ℝ :=
  (if i=j then 1 else 0)-∑ h,pm i h*D h j

theorem row_norm (D : Fin 8→Fin 8→ℝ)
    (tight : ∀ h j : Fin 8,((logged (shortOut[h.val]!)).jb.d[j.val]!).bound (D h j))
    (i : Fin 8) : ∑ j,|diff D i j|≤(1/2:ℝ) := by
  have bnd (j : Fin 8) : |diff D i j|≤(entry i.val j.val:ℝ)/(U:ℝ) := by
    let f (h : Nat) := (Box.point ((shortM[i.val]!)[h]!)).mul ((logged (shortOut[h]!)).jb.d[j.val]!)
    let s (h : Nat) := pm i (varIx h)*D (varIx h) j
    have db : (dot8 f).bound (∑ h : Fin 8,pm i h*D h j) := by
      have e : ∑ h : Fin 8,s h.val=∑ h : Fin 8,pm i h*D h j := by simp [s]
      rw [←e];apply dot_bound;intro h hh
      let hf : Fin 8 := ⟨h,hh⟩
      have v : varIx h=hf := Fin.ext (Nat.mod_eq_of_lt hh)
      simp only [f,s,v,pm,hf]
      exact Box.bound_mul (Box.bound_point _) (tight hf j)
    have ib : (if i.val=j.val then oneB else zeroB).bound (if i=j then (1:ℝ) else 0) := by
      by_cases he : i=j
      · subst j;simp [oneB,Box.bound,Box.point]
      · have hv : i.val≠j.val := fun h=>he (Fin.ext h)
        simp [he,hv,zeroB,Box.bound,Box.point]
    exact abs_bound (show ((if i.val=j.val then oneB else zeroB).sub (dot8 f)).bound (diff D i j)
      from by simpa [Box.sub,diff,sub_eq_add_neg] using Box.bound_add ib (Box.bound_neg db))
  have lv : lip i.val=∑ j : Fin 8,entry i.val j.val := fold_range8 _
  calc ∑ j,|diff D i j|≤∑ j : Fin 8,(entry i.val j.val:ℝ)/(U:ℝ) := Finset.sum_le_sum (fun j _=>bnd j)
       _ = (lip i.val:ℝ)/(U:ℝ) := by rw [lv];push_cast; simp only [div_eq_mul_inv,Finset.sum_mul]
       _ ≤ 1/2 := (budget i).2

theorem difference_identity {D : Fin 8→Fin 8→ℝ} {x y : V8}
    (h : ∀ i,residual x i-residual y i=∑ j,D i j*(x j-y j)) (i : Fin 8) :
    (x-pre (residual x)) i-(y-pre (residual y)) i=∑ j,diff D i j*(x j-y j) := by
  have main : pre (residual x) i-pre (residual y) i=
      ∑ j,(∑ h,pm i h*D h j)*(x j-y j) := by
    change (∑ h,pm i h*residual x h)-(∑ h,pm i h*residual y h)=_
    rw [←Finset.sum_sub_distrib]
    calc ∑ h,(pm i h*residual x h-pm i h*residual y h)
        = ∑ h, pm i h*(residual x h-residual y h) := by
            apply Finset.sum_congr rfl;intros;ring
       _ = _ := by
          simp only [h,Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro j _
          rw [Finset.sum_mul];apply Finset.sum_congr rfl;intros;ring
  have delta : ∑ j : Fin 8, (if i=j then (1:ℝ) else 0)*(x j-y j)=x i-y i := by simp [ite_mul]
  simp only [diff,sub_mul,Finset.sum_sub_distrib,delta,←main,Pi.sub_apply];ring

/-- A fully native Krawczyk-type real existence theorem for the eight generated rational
residuals, via certified two-point differences rather than differentiability assumptions. -/
theorem isolated_real_root :
    ∃! x : V8, x∈Metric.closedBall origin radiusR ∧ residual x=0 := by
  apply ERKContraction.unique_root_of_preconditioned_ball residual pre pre_inj origin radiusR radius_pos
  · apply (dist_pi_le_iff (div_nonneg radius_pos.le (by norm_num) : 0≤radiusR/2)).2
    intro j;rw [Real.dist_eq]
    simpa only [Pi.sub_apply,sub_sub_cancel_left,abs_neg] using center_component j
  · intro x hx y hy
    have cert (i : Fin 8) : ∃ d : V8, (∀ j : Fin 8,((logged (shortOut[i.val]!)).jb.d[j.val]!).bound (d j)) ∧
        residual x i-residual y i=∑ j,d j*(x j-y j) := by
      have sc:=(true_registers x y (ball_adm hx) (ball_adm hy) _ (out_good i)).2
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

#print axioms isolated_real_root
end ERKShort
