module

public import RKCert.ReviewedNative.IntegerPolyRootReplay
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.NormNum

@[expose] public section
/-! A signed coefficient certificate excluding every nonpositive value,
independent of real completeness or root-counting algorithms. -/
namespace RKResearch.Certified.IntegerPolyRootReplay

def weakAlternation : Bool→ZP→Bool
  | _,[] => true
  | true,a::p => decide (0≤a) && weakAlternation false p
  | false,a::p => decide (a≤0) && weakAlternation true p

def strictAlternation : ZP→Bool
  | [] => false
  | a::p => (decide (0<a) && weakAlternation false p) || (decide (a<0) && weakAlternation true p)

section
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem weakAlternation_sound (g : K) (hg : g≤0) (p : ZP) :
    (weakAlternation true p=true → 0≤eval p g) ∧
    (weakAlternation false p=true → eval p g≤0) := by
  induction p with
  | nil => exact ⟨fun _=>le_rfl,fun _=>le_rfl⟩
  | cons a p ih =>
    constructor
    · intro h
      have v := Bool.and_eq_true_iff.mp h
      have ha : (0:ℤ)≤a := of_decide_eq_true v.1
      have ca : (0:K)≤(a:K) := by exact_mod_cast ha
      exact add_nonneg ca (mul_nonneg_of_nonpos_of_nonpos hg (ih.2 v.2))
    · intro h
      have v := Bool.and_eq_true_iff.mp h
      have ha : a≤(0:ℤ) := of_decide_eq_true v.1
      have ca : (a:K)≤(0:K) := by exact_mod_cast ha
      exact add_nonpos ca (mul_nonpos_of_nonpos_of_nonneg hg (ih.1 v.2))

theorem strictAlternation_sound (g : K) (hg : g≤0) (p : ZP)
    (h : strictAlternation p=true) : eval p g≠0 := by
  cases p with
  | nil => contradiction
  | cons a p =>
    change ((decide (0<a) && weakAlternation false p) || (decide (a<0) && weakAlternation true p))=true at h
    rcases Bool.or_eq_true_iff.mp h with pos|neg
    · have t:=Bool.and_eq_true_iff.mp pos
      have ha : (0:ℤ)<a := of_decide_eq_true t.1
      have ca : (0:K)<(a:K) := by exact_mod_cast ha
      exact ne_of_gt (add_pos_of_pos_of_nonneg ca (mul_nonneg_of_nonpos_of_nonpos hg ((weakAlternation_sound g hg p).2 t.2)))
    · have t:=Bool.and_eq_true_iff.mp neg
      have ha : a<(0:ℤ) := of_decide_eq_true t.1
      have ca : (a:K)<(0:K) := by exact_mod_cast ha
      exact ne_of_lt (add_neg_of_neg_of_nonpos ca (mul_nonpos_of_nonpos_of_nonneg hg ((weakAlternation_sound g hg p).1 t.2)))

end
end RKResearch.Certified.IntegerPolyRootReplay
