module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Polynomial.Div

@[expose] public section
namespace RKResearch.Certified.ValuationFiniteJet

open Polynomial

variable {R : Type*} [CommRing R]

/-- Factoring the difference of two evaluations gives the usual derivative
at coincidence. All coefficients stay in the original ring. -/
theorem divided_difference (f : R[X]) (a : R) :
    ∃ q : R[X], (∀ x,f.eval x-f.eval a=(x-a)*q.eval x) ∧
      q.eval a=f.derivative.eval a := by
  obtain ⟨q,h⟩ := X_sub_C_dvd_sub_C_eval (p:=f) (a:=a)
  refine ⟨q,?_,?_⟩
  · intro x
    simpa only [eval_sub,eval_C,eval_mul,eval_X] using congrArg (fun p : R[X]=>p.eval x) h
  · have e := congrArg (fun p : R[X]=>p.derivative.eval a) h
    simpa only [derivative_sub,derivative_C,sub_zero,derivative_mul,derivative_X,one_mul,
      eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero] using e.symm

variable [IsLocalRing R]

/-- At a simple residue root, a polynomial approximation through a power of
η also approximates any actual root with that same reduction. -/
theorem implicit_root_close (S : R[X]) (a z η : R) (k : ℕ)
    (same : IsLocalRing.residue R a=IsLocalRing.residue R z)
    (simple : IsLocalRing.residue R (S.derivative.eval z)≠0)
    (actual : S.eval a=0) (jet : η^k∣S.eval z) : η^k∣a-z := by
  let ρ := IsLocalRing.residue R
  obtain ⟨q,diff,deriv⟩ := divided_difference S z
  have same' : ρ a=ρ z := same
  have r : ρ (q.eval a)=ρ (q.eval z) := by
    rw [←eval_map_apply,←eval_map_apply,same']
  have nonzero : ρ (q.eval a)≠0 := by
    rw [r,deriv]
    exact simple
  have unit : IsUnit (q.eval a) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mp nonzero
  apply (unit.dvd_mul_right).mp
  rw [←diff,actual,zero_sub]
  exact dvd_neg.mpr jet

/-- A leading term found on a finite implicit jet gives original
nonvanishing, without completion or infinite series. -/
theorem implicit_jet_nonzero [IsDomain R] (S H : R[X]) (a z η c : R) (m : ℕ)
    (ηnz : η≠0) (ηsmall : IsLocalRing.residue R η=0)
    (same : IsLocalRing.residue R a=IsLocalRing.residue R z)
    (simple : IsLocalRing.residue R (S.derivative.eval z)≠0)
    (actual : S.eval a=0) (jet : η^(m+1)∣S.eval z)
    (leading : H.eval z=η^m*c) (cnz : IsLocalRing.residue R c≠0) : H.eval a≠0 := by
  have close := implicit_root_close S a z η (m+1) same simple actual jet
  obtain ⟨q,diff,_⟩ := divided_difference H z
  have corr : η^(m+1)∣H.eval a-H.eval z := by
    rw [diff]
    exact close.mul_right _
  intro vanished
  rw [vanished,zero_sub,leading] at corr
  obtain ⟨w,e⟩ := dvd_neg.mp corr
  have c' : c=η*w := mul_left_cancel₀ (pow_ne_zero m ηnz) (by
    simpa only [pow_succ,mul_assoc] using e)
  apply cnz
  rw [c',map_mul,ηsmall,zero_mul]

end RKResearch.Certified.ValuationFiniteJet
