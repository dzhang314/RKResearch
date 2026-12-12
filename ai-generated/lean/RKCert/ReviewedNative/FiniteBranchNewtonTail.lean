module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Div
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

@[expose] public section

/-! Extend a paid finite Newton chart jet to any required
evaluation precision while preserving its open-tail class.
Only the constant derivative in K is inverted. No power-series
root or adic completion is needed. -/
namespace RKResearch.Certified.FiniteBranchSeparation
open Polynomial

variable {K : Type*} [Field K]

private theorem finite_simple_root_bump (F : (K[X])[X]) (z : K[X]) (n : ℕ)
    (positive : 0<n) (simple : (F.derivative.eval z).coeff 0≠0)
    (root : (X:K[X])^n∣F.eval z) :
    ∃ δ : K[X],(X:K[X])^n∣δ ∧ (X:K[X])^(n+1)∣F.eval (z+δ) := by
  obtain ⟨q,hq⟩:=root
  let d := (F.derivative.eval z).coeff 0
  let b := -(q.coeff 0/d)
  let δ : K[X] := (X:K[X])^n*C b
  have hd : d≠0 := simple
  have cancel : d*(q.coeff 0/d)=q.coeff 0 := by rw [mul_comm,div_mul_cancel₀ _ hd]
  have head : (F.derivative.eval z*C b+q).coeff 0=0 := by
    rw [coeff_add,mul_coeff_zero,coeff_C_zero]
    change d*b+q.coeff 0=0
    rw [show b= -(q.coeff 0/d) from rfl,mul_neg,cancel,neg_add_cancel]
  have δdvd : (X:K[X])^n∣δ := ⟨C b,rfl⟩
  obtain ⟨Q,hQ⟩:=exists_mul_sq_add_linear_part_eq_eval_add F z δ
  have sum : F.eval (z+δ)=Q*δ^2+(X:K[X])^n*(F.derivative.eval z*C b+q) := by
    rw [←hQ,hq]
    dsimp only [δ]
    ring
  have square : (X:K[X])^(n+1)∣Q*δ^2 := by
    apply dvd_mul_of_dvd_right _ Q
    apply dvd_trans (pow_dvd_pow (X:K[X]) (show n+1≤n*2 by omega))
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd δdvd 2
  have linear : (X:K[X])^(n+1)∣(X:K[X])^n*(F.derivative.eval z*C b+q) := by
    rw [pow_succ]
    exact mul_dvd_mul_left _ (X_dvd_iff.mpr head)
  refine ⟨δ,δdvd,?_⟩
  rw [sum]
  exact dvd_add square linear

/-- Extend a nonmonic jet by any symbolic number of steps,
without changing its representative modulo its original cut. -/
theorem finite_simple_root_extend (F : (K[X])[X]) (seed : K[X]) (L N : ℕ)
    (positive : 0<L) (simple : (F.derivative.eval seed).coeff 0≠0)
    (seedFit : (X:K[X])^L∣F.eval seed) :
    ∃ z : K[X],(X:K[X])^L∣z-seed ∧ (X:K[X])^(L+N)∣F.eval z := by
  induction N with
  | zero=>
    refine ⟨seed,?_ ,?_⟩
    · rw [sub_self]
      exact dvd_zero _
    · simpa only [Nat.add_zero] using seedFit
  | succ N ih=>
    obtain ⟨z,close,fit⟩:=ih
    have t : (X:K[X])∣(X:K[X])^L := by
      simpa only [pow_one] using (pow_dvd_pow (X:K[X]) (Nat.succ_le_of_lt positive))
    have drv : (X:K[X])∣F.derivative.eval z-F.derivative.eval seed :=
      dvd_trans (dvd_trans t close) (sub_dvd_eval_sub z seed F.derivative)
    have same : (F.derivative.eval z).coeff 0=(F.derivative.eval seed).coeff 0 :=
      sub_eq_zero.mp (by simpa only [coeff_sub] using (X_dvd_iff.mp drv))
    have live : (F.derivative.eval z).coeff 0≠0 := by rw [same]; exact simple
    obtain ⟨δ,dδ,hδ⟩:=finite_simple_root_bump F z (L+N)
      (positive.trans_le (Nat.le_add_right L N)) live fit
    refine ⟨z+δ,?_,hδ⟩
    rw [show z+δ-seed=(z-seed)+δ by ring]
    exact dvd_add close (dvd_trans (pow_dvd_pow (X:K[X]) (Nat.le_add_right L N)) dδ)

/-- Read the linear derivative directly from the checked
constant face and the exact constant of a finite jet. -/
theorem finite_face_derivative_read (F : (K[X])[X]) (G z : K[X]) (a : K)
    (face : F.map (evalRingHom (0:K))=G) (same : z.coeff 0=a) :
    (F.derivative.eval z).coeff 0=G.derivative.eval a := by
  rw [coeff_zero_eq_eval_zero]
  change (evalRingHom (0:K)) (F.derivative.eval z)=_
  rw [←eval_map_apply,←derivative_map,face]
  change G.derivative.eval (z.eval 0)=_
  rw [←coeff_zero_eq_eval_zero,same]

/-- A root at any demanded precision, still in the exact class
of the checked chart jet so the same universal I-tail applies. -/
theorem finite_branch_root_and_order_of_open_tail (S I F B : (K[X])[X]) (seed jet : K[X])
    (k L m n N : ℕ) (positive : 0<L)
    (gate : S.comp (C seed+C ((X:K[X])^k)*X)=C ((X:K[X])^m)*F)
    (jetFit : (X:K[X])^L∣F.eval jet) (simple : (F.derivative.eval jet).coeff 0≠0)
    (tail : I.comp (C (seed+(X:K[X])^k*jet)+C ((X:K[X])^(k+L))*X)=C ((X:K[X])^n)*B) :
    ∃ r : K[X],(X:K[X])^(k+L)∣r-(seed+(X:K[X])^k*jet) ∧
      (X:K[X])^N∣S.eval r ∧ (X:K[X])^n∣I.eval r := by
  obtain ⟨a,close,aroot⟩:=finite_simple_root_extend F jet L N positive simple jetFit
  obtain ⟨w,hw⟩:=close
  let r := seed+(X:K[X])^k*a
  have form : r=seed+(X:K[X])^k*jet+(X:K[X])^(k+L)*w := by
    calc
      _=seed+(X:K[X])^k*jet+(X:K[X])^k*(a-jet) := by unfold r; ring
      _=_ := by rw [hw,pow_add,mul_assoc]
  refine ⟨r,?_,?_,?_⟩
  · rw [form,add_sub_cancel_left]
    exact dvd_mul_right _ _
  · have h := congrArg (fun P : (K[X])[X]=>P.eval a) gate
    have read : S.eval r=(X:K[X])^m*F.eval a := by
      dsimp only [r]
      simpa only [eval_comp,eval_add,eval_C,eval_mul,eval_X] using h
    rw [read]
    exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow (X:K[X]) (Nat.le_add_left N L)) aroot) _
  · have h := congrArg (fun P : (K[X])[X]=>P.eval w) tail
    have read : I.eval r=(X:K[X])^n*B.eval w := by
      rw [form]
      simpa only [eval_comp,eval_add,eval_C,eval_mul,eval_X] using h
    rw [read]
    exact dvd_mul_right _ _

end RKResearch.Certified.FiniteBranchSeparation
