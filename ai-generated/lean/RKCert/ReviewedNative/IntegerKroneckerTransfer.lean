module

public import RKCert.ReviewedNative.IntegerKroneckerCircuit
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section

/-! A single bounded signed-integer evaluation proves a bivariate
identity. The stride exceeds the degree in the first variable; there
is no restriction on the degree in the second variable. -/
namespace RKResearch.Certified.IntegerPolyRootReplay.Kronecker
open Polynomial
local notation "val" => RKResearch.Certified.IntegerPolyRootReplay.eval

variable {R : Type*} [CommRing R] [Nontrivial R]

theorem horner_degree (p : ZP) : (val p (X:R[X])).natDegree ≤ p.length-1 := by
  induction p with
  | nil => simp [IntegerPolyRootReplay.eval]
  | cons a p ih =>
    cases p with
    | nil => simp [IntegerPolyRootReplay.eval]
    | cons b q =>
      change ((a:R[X])+X*val (b::q) X).natDegree ≤ _
      refine (natDegree_add_le_of_le (natDegree_intCast (R:=R) a).le
        (natDegree_mul_le_of_le (natDegree_X (R:=R)).le ih)).trans ?_
      simp only [List.length_cons,Nat.zero_max]
      omega

theorem value_degree (y : R) (p : Circuit) : (value (X:R[X]) (C y) p).natDegree ≤ xDegree p := by
  induction p with
  | atom p => exact horner_degree p
  | y => exact (natDegree_C y).le
  | add p q hp hq => exact natDegree_add_le_of_le hp hq
  | sub p q hp hq => exact natDegree_sub_le_of_le hp hq
  | mul p q hp hq => exact natDegree_mul_le_of_le hp hq

def check (m B : ℕ) (p q : Circuit) : Bool :=
  decide (max (xDegree p) (xDegree q)<m) &&
    decide (magnitude p + magnitude q < B) &&
    decide (value (B:ℤ) ((B:ℤ)^m) p=value (B:ℤ) ((B:ℤ)^m) q)

theorem of_check (x y : R) {m B : ℕ} {p q : Circuit} (ok : check m B p q=true) :
    value x y p=value x y q := by
  obtain ⟨h₀,h₁⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨h₂,h₃⟩:=Bool.and_eq_true_iff.mp h₀
  have deg : max (xDegree p) (xDegree q)<m:=of_decide_eq_true h₂
  have small : magnitude p+magnitude q<B:=of_decide_eq_true h₃
  have raw : value (B:ℤ) ((B:ℤ)^m) p=value (B:ℤ) ((B:ℤ)^m) q:=of_decide_eq_true h₁
  have ordinary : Packing.equalCheck B (substitute m p) (substitute m q)=true := by
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true ?_,decide_eq_true ?_⟩
    · simpa only [value_substitute] using raw
    · simpa only [bound_substitute] using small
  have diag : value (X:R[X]) (X^m) p=value X (X^m) q:=by
    simpa only [value_substitute] using (Packing.eq_of_packed (X:R[X]) ordinary)
  let E : R[X] := value X (C y) p-value X (C y) q
  have divisor : X^m-C y ∣ E := by
    have h:=second_congr (X:R[X]) (X^m) (C y) (.sub p q)
    simpa only [value,diag,sub_self,zero_sub,dvd_neg] using h
  have e : E=0 := by
    by_contra hn
    have hm : m≠0:=Nat.ne_of_gt ((Nat.zero_le _).trans_lt deg)
    have d:=(monic_X_pow_sub_C y hm).natDegree_le_of_dvd hn divisor
    rw [natDegree_X_pow_sub_C] at d
    exact (Nat.not_le_of_lt ((natDegree_sub_le_of_le (value_degree y p) (value_degree y q)).trans_lt deg)) d
  have h:=congrArg (Polynomial.evalRingHom x) (sub_eq_zero.mp e)
  simpa only [map_value,coe_evalRingHom,eval_X,eval_C] using h

end RKResearch.Certified.IntegerPolyRootReplay.Kronecker
