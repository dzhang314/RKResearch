module
public import ERK12NativeFixedCompletionJacobi
public import ERK12NativeFourModelAnchoredLift
public import ERK12NativeAnchoredGridPrimitive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial CardinalPair
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def originalLobattoPolynomial : K[X] := C (132:K)*fixedCompletionD

theorem original_lobatto_poly_eval (x : K) :
    (originalLobattoPolynomial (K:=K)).eval x=originalLobattoClockD x := by
  simp only [originalLobattoPolynomial,fixedCompletionD,fixedCompletionLower,eval_mul,eval_C,
    eval_add,eval_sub,eval_neg,eval_pow,eval_X,originalLobattoClockD]
  field_simp <;> ring

theorem original_lobatto_poly_degree_le :
    (originalLobattoPolynomial (K:=K)).natDegree ≤ 5 :=
  (natDegree_C_mul_le _ _).trans fixed_completion_D_degree.le

/-- Always factor the genuine scalar anchor as f=X·F. This
one normalized numerator handles either value of Q(0).
If Q itself has an origin factor, Q F is literally (Q/X) f. -/
def coprimeAnchoredNumerator (Q F p : K[X]) : K[X] :=
  Q*F+originalLobattoPolynomial*p

theorem coprime_anchored_num_eval (Q F p : K[X]) (x : K) :
    (coprimeAnchoredNumerator Q F p).eval x=
      Q.eval x*F.eval x+originalLobattoClockD x*p.eval x := by
  simp only [coprimeAnchoredNumerator,eval_add,eval_mul,original_lobatto_poly_eval]

theorem coprime_anchored_num_eval_cleared (Q F p : K[X]) (x : K) :
    Q.eval x*((X:K[X])*F).eval x+(x*originalLobattoClockD x)*p.eval x=
      x*(coprimeAnchoredNumerator Q F p).eval x := by
  rw [coprime_anchored_num_eval,eval_mul,eval_X]
  ring

theorem coprime_anchored_num_at_origin (Q F p : K[X]) (pole : Q.eval 0=0) :
    (coprimeAnchoredNumerator Q F p).eval 0=originalLobattoClockD 0*p.eval 0 := by
  rw [coprime_anchored_num_eval,pole,zero_mul,zero_add]

theorem coprime_anchored_num_degree (Q F p : K[X]) {r k : ℕ}
    (qd : Q.natDegree ≤ r) (fd : F.natDegree ≤ k) (pd : p.natDegree+5 ≤ r+k) :
    (coprimeAnchoredNumerator Q F p).natDegree ≤ r+k := by
  unfold coprimeAnchoredNumerator
  apply natDegree_add_le_of_degree_le (natDegree_mul_le.trans (Nat.add_le_add qd fd))
  exact natDegree_mul_le.trans ((Nat.add_le_add_right original_lobatto_poly_degree_le _).trans
    (by omega))

/-- Only true fixed model roots are divided by Q. A foreign
raw pole, including the numeric origin, is never used as
an interpolatory denominator. No global root solver is needed. -/
theorem coprime_normalized_numerator_surjective
    (M : Finset K) (five : M.card=5)
    (root : ∀ x ∈ M,originalLobattoClockD x=0)
    (Q : K[X]) {r : ℕ} (r1 : 1 ≤ r) (qd : Q.natDegree ≤ r)
    (guard : ∀ x ∈ M,Q.eval x≠0)
    (num : K[X]) (bound : num.natDegree ≤ r+4) :
    ∃ F p : K[X],F.natDegree ≤ 4 ∧ p.natDegree+1 ≤ r ∧
      num=coprimeAnchoredNumerator Q F p := by
  let D := fixedCompletionD (K:=K)
  let F := Lagrange.interpolate M id (fun x=>num.eval x/Q.eval x)
  have fd : F.natDegree ≤ 4 := by
    by_cases z : F=0
    · simp [z]
    have q := Lagrange.degree_interpolate_lt (s:=M) (v:=id)
      (fun x : K=>num.eval x/Q.eval x) (Set.injOn_id (M:Set K))
    change F.degree<(M.card:WithBot ℕ) at q
    have h := (natDegree_lt_iff_degree_lt z).mpr q
    omega
  have same (x : K) (hx : x∈M) : (num-Q*F).eval x=0 := by
    have h := Lagrange.eval_interpolate_at_node (s:=M) (v:=id)
      (fun x : K=>num.eval x/Q.eval x) (Set.injOn_id (M:Set K)) hx
    change F.eval x=num.eval x/Q.eval x at h
    rw [eval_sub,eval_mul,h,mul_comm,div_mul_cancel₀ _ (guard x hx),sub_self]
  obtain ⟨u,rep⟩ := exact_quotient_on_full_monic_grid M D fixed_completion_D_monic
    (by omega) (fixed_completion_D_degree.trans five.symm)
    (fun x hx=>(fixed_completion_D_is_original_root x).mpr (root x hx)) (num-Q*F) same
  have ud : u.natDegree+1 ≤ r := by
    by_cases z : u=0
    · simpa only [z,natDegree_zero,zero_add] using r1
    have half : (Q*F).natDegree ≤ r+4 := natDegree_mul_le.trans (Nat.add_le_add qd fd)
    have way : (num-Q*F).natDegree ≤ r+4 := (natDegree_sub_le _ _).trans (max_le bound half)
    rw [rep,natDegree_mul fixed_completion_D_monic.ne_zero z,
      show D.natDegree=5 from fixed_completion_D_degree] at way
    omega
  let p := C (132:K)⁻¹*u
  have pd : p.natDegree+1 ≤ r := (Nat.add_le_add_right (natDegree_C_mul_le _ _) _).trans ud
  have pRep : (originalLobattoPolynomial (K:=K))*p=D*u := by
    calc
      _ = (C (132:K)*C (132:K)⁻¹)*(D*u) := by
        dsimp only [originalLobattoPolynomial,p,D]
        ring
      _ = _ := by rw [←map_mul,mul_inv_cancel₀ (by norm_num : (132:K)≠0),map_one,one_mul]
  refine ⟨F,p,fd,pd,?_⟩
  rw [coprimeAnchoredNumerator,pRep]
  linear_combination rep

/-- Exact original model read from the normalized numerator. -/
theorem coprime_weighted_root_read {Q F p : K[X]} {x : K}
    (dx : originalLobattoClockD x=0) (qx : Q.eval x≠0) :
    ((X:K[X])*F).eval x=(x/Q.eval x)*(coprimeAnchoredNumerator Q F p).eval x := by
  rw [coprime_anchored_num_eval,dx,zero_mul,add_zero,eval_mul,eval_X]
  field_simp [qx]

/-- The genuine primitive of a degree-five anchored input
again has a factored scalar anchor and earns one extra degree. -/
theorem primitive_anchored_factored_quintic (F : K[X]) (fd : F.natDegree ≤ 4) :
    ∃ G : K[X],G.natDegree ≤ 5 ∧ primitive ((X:K[X])*F)=(X:K[X])*G := by
  have deg : ((X:K[X])*F).natDegree ≤ 5 :=
    natDegree_mul_le_of_le (natDegree_X_le (R:=K)) fd
  have anchor : ((X:K[X])*F).eval 0=0 := by rw [eval_mul,eval_X,zero_mul]
  obtain ⟨U,Ud,rep⟩ := reviewed_anchored_quintic_primitive_double_factor ((X:K[X])*F) deg anchor
  refine ⟨(X:K[X])*U,natDegree_mul_le_of_le (natDegree_X_le (R:=K)) Ud,?_⟩
  rw [rep,pow_two,mul_assoc]

/-- The active model reads are exactly the fixed roots not yet
contained in the actual measured numerator event hull. This is
not a premise that at least three of those roots survived. -/
theorem coprime_actual_model_weight_ne_iff_not_event
    (B : Finset K) (Q : K[X]) {x : K} (x0 : x≠0) (qx : Q.eval x≠0) :
    (x/Q.eval x)*(finiteClockFactors B).eval x≠0 ↔ x ∉ B := by
  constructor
  · intro h xB
    exact h (by rw [finite_clock_factors_eval_zero B xB,mul_zero])
  · intro off
    exact mul_ne_zero (div_ne_zero x0 qx) (finite_clock_factors_eval_nonzero B off)

#print axioms coprime_normalized_numerator_surjective
#print axioms primitive_anchored_factored_quintic
#print axioms coprime_actual_model_weight_ne_iff_not_event
end
end RKResearch.Certified.Graded.ERK12
end
