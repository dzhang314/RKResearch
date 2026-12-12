module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveSectionMap
public import Mathlib.Algebra.Polynomial.Eval.Degree
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Three exact signed univariate samples pay the universal
first quadratic incidence tail. All ordinate terms of degrees
at least three already have the requisite diagonal factor. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial

theorem affine_tail_dvd_of_three_signed_samples {R : Type*} [CommRing R]
    (P : R[X]) (t seed half : R) (cut step : ℕ) (grade : cut≤3*step)
    (halfTwo : half*(2:R)=1)
    (atZero : t^cut∣P.eval seed) (atPlus : t^cut∣P.eval (seed+t^step))
    (atMinus : t^cut∣P.eval (seed-t^step)) :
    C (t^cut)∣P.comp (C seed+C (t^step)*X) := by
  let W := P.comp (C seed+C (t^step)*X)
  let Q := C (W.coeff 0)+C (W.coeff 1)*X+C (W.coeff 2)*X^2
  have upper (j : ℕ) (hj : 3≤j) : t^cut∣W.coeff j := by
    have form : (C seed+X).comp (C (t^step)*X)=C seed+C (t^step)*X := by
      rw [add_comp,C_comp,X_comp]
    dsimp only [W]
    rw [←form,←comp_assoc,comp_C_mul_X_coeff,←pow_mul]
    exact dvd_mul_of_dvd_right
      (pow_dvd_pow t (grade.trans (by simpa only [mul_comm] using (Nat.mul_le_mul_left step hj)))) _
  have qcoeff (j : ℕ) : Q.coeff j=
      (if j=0 then W.coeff 0 else 0)+(if j=1 then W.coeff 1 else 0)+(if j=2 then W.coeff 2 else 0) := by
    simp only [Q,coeff_add,coeff_C,coeff_C_mul_X,coeff_C_mul_X_pow]
  have remainder : C (t^cut)∣W-Q := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro j
    rw [coeff_sub,qcoeff]
    by_cases h0 : j=0
    · subst j
      simp
    by_cases h1 : j=1
    · subst j
      simp
    by_cases h2 : j=2
    · subst j
      simp
    simp only [if_neg h0,if_neg h1,if_neg h2,zero_add,sub_zero]
    exact upper j (by omega)
  have project (x : R) (fit : t^cut∣W.eval x) : t^cut∣Q.eval x := by
    have r := _root_.map_dvd (evalRingHom x) remainder
    change (C (t^cut)).eval x∣(W-Q).eval x at r
    rw [eval_C,eval_sub] at r
    simpa only [sub_sub_cancel] using (dvd_sub fit r)
  have wZero : W.eval 0=P.eval seed := by simp [W,eval_comp]
  have wPlus : W.eval 1=P.eval (seed+t^step) := by simp [W,eval_comp]
  have wMinus : W.eval (-1)=P.eval (seed-t^step) := by simp [W,eval_comp,sub_eq_add_neg]
  have q0 : t^cut∣W.coeff 0 := by simpa [Q] using (project 0 (wZero.symm ▸ atZero))
  have plus : t^cut∣W.coeff 1+W.coeff 2 := by
    have h := project 1 (wPlus.symm ▸ atPlus)
    have read : Q.eval 1=W.coeff 0+(W.coeff 1+W.coeff 2) := by simp [Q,add_assoc]
    rw [read] at h
    simpa only [add_sub_cancel_left] using (dvd_sub h q0)
  have minus : t^cut∣-W.coeff 1+W.coeff 2 := by
    have h := project (-1) (wMinus.symm ▸ atMinus)
    have read : Q.eval (-1)=W.coeff 0+(-W.coeff 1+W.coeff 2) := by simp [Q,add_assoc]
    rw [read] at h
    simpa only [add_sub_cancel_left] using (dvd_sub h q0)
  have q1 : t^cut∣W.coeff 1 := by
    have h : W.coeff 1=half*((W.coeff 1+W.coeff 2)-(-W.coeff 1+W.coeff 2)) := by
      calc
        _=(half*2)*W.coeff 1 := by rw [halfTwo,one_mul]
        _=_ := by ring
    rw [h]
    exact dvd_mul_of_dvd_right (dvd_sub plus minus) _
  have q2 : t^cut∣W.coeff 2 := by
    have h : W.coeff 2=half*((W.coeff 1+W.coeff 2)+(-W.coeff 1+W.coeff 2)) := by
      calc
        _=(half*2)*W.coeff 2 := by rw [halfTwo,one_mul]
        _=_ := by ring
    rw [h]
    exact dvd_mul_of_dvd_right (dvd_add plus minus) _
  change C (t^cut)∣W
  apply (C_dvd_iff_dvd_coeff _ _).mpr
  intro j
  by_cases h0 : j=0
  · simpa only [h0] using q0
  by_cases h1 : j=1
  · simpa only [h1] using q1
  by_cases h2 : j=2
  · simpa only [h2] using q2
  exact upper j (by omega)

variable {K : Type*} [Field K] [CharZero K]

noncomputable def quadraticJetCentre (b : K) (jet : K[X]) : K[X] :=
  C ((3+b)/2)+(X:K[X])*jet

/-- The target is the original primitive I3 at the same first
opening and diagonal, not an independently normalized tape. -/
theorem actual_quadratic_I3_open_tail_of_three_samples (a b : K) (jet : K[X])
    (zero : (X:K[X])^46∣(archiveOppositeI3 (X:K[X]) (C (1+a))).eval (quadraticJetCentre b jet))
    (plus : (X:K[X])^46∣(archiveOppositeI3 (X:K[X]) (C (1+a))).eval
      (quadraticJetCentre b jet+(X:K[X])^19))
    (minus : (X:K[X])^46∣(archiveOppositeI3 (X:K[X]) (C (1+a))).eval
      (quadraticJetCentre b jet-(X:K[X])^19)) :
    C ((X:K[X])^46)∣(archiveOppositeI3 (X:K[X]) (C (1+a))).comp
      (C (quadraticJetCentre b jet)+C ((X:K[X])^19)*X) := by
  have half : (C (1/2:K) : K[X])*(2:K[X])=1 := by
    calc
      _=C ((1/2:K)*2) := by simp only [map_mul,map_ofNat]
      _=1 := by norm_num
  exact affine_tail_dvd_of_three_signed_samples _ (X:K[X]) _ _ 46 19 (by decide) half zero plus minus

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
