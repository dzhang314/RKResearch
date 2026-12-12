module

public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.GroupWithZero.Divisibility
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! Finite interpolation over K[t] with a uniform bound on
pairwise orders of separation. Division in the second variable
is only by the monic polynomial V−r. No root completion or
division by a nonconstant coefficient is needed. -/
namespace RKResearch.Certified.FiniteBranchSeparation
open Polynomial

variable {K : Type*} [Field K]

/-- A bounded *exact* order of a difference witnessed by the
constant coefficient after its leading t-power is removed. -/
def BoundedSeparation (d : ℕ) (x y : K[X]) : Prop :=
  ∃ e≤d,∃ U : K[X], y-x=(X:K[X])^e*U ∧ U.coeff 0≠0

theorem bounded_separation_of_coefficient (x y : K[X]) (d e : ℕ) (he : e≤d)
    (zero : ∀ j<e,(y-x).coeff j=0) (live : (y-x).coeff e≠0) :
    BoundedSeparation d x y := by
  obtain ⟨U,hU⟩:=X_pow_dvd_iff.mpr zero
  refine ⟨e,he,U,hU,?_⟩
  have read : (y-x).coeff e=U.coeff 0 := by
    rw [hU]
    simpa only [Nat.zero_add] using (coeff_X_pow_mul U e 0)
  intro h
  exact live (read.trans h)

/-- Cancellation of a trailing unit is proved from its exact
constant coefficient; it is not assumed to be a polynomial unit. -/
theorem X_pow_dvd_of_trailing_mul (U P : K[X]) (unit : U.coeff 0≠0) (n : ℕ)
    (h : (X:K[X])^n ∣ U*P) : (X:K[X])^n ∣ P := by
  induction n generalizing P with
  | zero=>simp
  | succ n ih=>
    have head := X_pow_dvd_iff.mp h 0 (Nat.zero_lt_succ n)
    rw [mul_coeff_zero] at head
    obtain ⟨Q,hQ⟩:=X_dvd_iff.mpr ((mul_eq_zero.mp head).resolve_left unit)
    rw [hQ,pow_succ'] at h ⊢
    rw [mul_left_comm U (X:K[X]) Q] at h
    exact mul_dvd_mul_left _ (ih Q ((mul_dvd_mul_iff_left X_ne_zero).mp h))

private theorem strip_exact_X_power (U P : K[X]) (unit : U.coeff 0≠0) (a n : ℕ)
    (h : (X:K[X])^(a+n)∣((X:K[X])^a*U)*P) : (X:K[X])^n∣P := by
  rw [pow_add,mul_assoc] at h
  exact X_pow_dvd_of_trailing_mul U P unit n
    ((mul_dvd_mul_iff_left (pow_ne_zero a X_ne_zero)).mp h)

private theorem degree_linear_quotient (F : (K[X])[X]) (r : K[X]) (m : ℕ)
    (fit : F.degree < (↑(m+1) : WithBot ℕ)) :
    (F /ₘ (X-C r)).degree < (m : WithBot ℕ) := by
  by_cases hQ : F /ₘ (X-C r)=0
  · rw [hQ, degree_zero]
    exact bot_lt_iff_ne_bot.mpr WithBot.coe_ne_bot
  · have hF : F≠0 := by
      intro h
      exact hQ (by rw [h,zero_divByMonic])
    have hn : F.natDegree<m+1 := (natDegree_lt_iff_degree_lt hF).mpr fit
    have one : 1≤F.natDegree := by
      have hL : (X-C r).degree≤F.degree := by
        by_contra h
        exact hQ ((divByMonic_eq_zero_iff (monic_X_sub_C r)).mpr (lt_of_not_ge h))
      rw [degree_X_sub_C,degree_eq_natDegree hF] at hL
      exact WithBot.coe_le_coe.mp hL
    apply (natDegree_lt_iff_degree_lt hQ).mp
    rw [natDegree_divByMonic _ (monic_X_sub_C r),natDegree_X_sub_C]
    omega

/-- For m nodes with pairwise t-order at most d, evaluation
precision L+(m−1)d suffices for coefficient precision L. -/
theorem C_X_pow_dvd_of_bounded_separated_evals (d L : ℕ) (rs : List K[X]) (F : (K[X])[X])
    (sep : rs.Pairwise (BoundedSeparation d))
    (degree : F.degree < (rs.length : WithBot ℕ))
    (fit : ∀ x∈rs,(X:K[X])^(L+(rs.length-1)*d)∣F.eval x) :
    C ((X:K[X])^L)∣F := by
  induction rs generalizing F with
  | nil=>
    by_cases hF : F=0
    · rw [hF]
      exact dvd_zero _
    · have bad : F.natDegree<0 := (natDegree_lt_iff_degree_lt hF).mpr degree
      exact (Nat.not_lt_zero _ bad).elim
  | cons r rs ih=>
    let Q := F /ₘ (X-C r)
    have form : F=C (F.eval r)+(X-C r)*Q := by
      dsimp only [Q]
      rw [←modByMonic_X_sub_C_eq_C_eval]
      exact (modByMonic_add_div F (X-C r)).symm
    simp only [List.length_cons,Nat.add_sub_cancel] at fit
    have hsep := List.pairwise_cons.mp sep
    have readQ (z : K[X]) (hz : z∈rs) :
        (X:K[X])^(L+(rs.length-1)*d)∣Q.eval z := by
      obtain ⟨e,he,U,hU,uLive⟩:=hsep.1 z hz
      have trim := dvd_sub (fit z (List.mem_cons_of_mem r hz)) (fit r List.mem_cons_self)
      have read : F.eval z=F.eval r+(z-r)*Q.eval z := by
        have h := congrArg (fun A : (K[X])[X]=>A.eval z) form
        simpa only [eval_add,eval_mul,eval_sub,eval_X,eval_C] using h
      have diff : F.eval z-F.eval r=(z-r)*Q.eval z := by
        rw [read,add_sub_cancel_left]
      have spend : e+(L+(rs.length-1)*d)≤L+rs.length*d := by
        obtain ⟨m,hm⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (List.length_pos_of_mem hz))
        rw [hm,Nat.succ_sub_one,Nat.succ_mul]
        omega
      have h := dvd_trans (pow_dvd_pow (X:K[X]) spend) trim
      rw [diff,hU] at h
      exact strip_exact_X_power U (Q.eval z) uLive e _ h
    have qDegree : Q.degree < (rs.length : WithBot ℕ) :=
      degree_linear_quotient F r rs.length degree
    have qDiv := ih Q hsep.2 qDegree readQ
    have constDiv : (X:K[X])^L∣F.eval r :=
      dvd_trans (pow_dvd_pow (X:K[X]) (Nat.le_add_right L _)) (fit r List.mem_cons_self)
    rw [form]
    exact dvd_add (_root_.map_dvd (C:K[X]→+*(K[X])[X]) constDiv)
      (dvd_mul_of_dvd_right qDiv _)

/-- Coefficient formulation at the same precision. -/
theorem X_pow_dvd_coeff_of_bounded_separated_evals (d L : ℕ) (rs : List K[X]) (F : (K[X])[X])
    (sep : rs.Pairwise (BoundedSeparation d))
    (degree : F.degree < (rs.length : WithBot ℕ))
    (fit : ∀ x∈rs,(X:K[X])^(L+(rs.length-1)*d)∣F.eval x)
    (j : ℕ) : (X:K[X])^L∣F.coeff j :=
  (C_dvd_iff_dvd_coeff _ _).mp (C_X_pow_dvd_of_bounded_separated_evals d L rs F sep degree fit) j

end RKResearch.Certified.FiniteBranchSeparation
