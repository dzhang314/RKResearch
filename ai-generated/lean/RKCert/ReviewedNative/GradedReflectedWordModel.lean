module

public import RKCert.ReviewedNative.GradedReflectedWordBeta
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.ShiftedWords.Mirror
variable {K : Type*} [Field K]

def paired : List (Letter K)→ℕ→ℕ→K
  | [],i,j=>beta K i j
  | .hop g::w,i,j=>paired w (i+1) j/((i+1:ℕ):K)-g*paired w i j
  | .mark x::w,i,j=>paired w (i+1) j-x*paired w i j

def reverse : List (Letter K)→List (Letter K)
  | []=>[]
  | .hop g::w=>reverse w++[.hop g]
  | .mark x::w=>reverse w++[.mark (1-x)]

def sign : List (Letter K)→K
  | []=>1
  | .hop _::w=>sign w
  | .mark _::w=> -sign w

variable [CharZero K]
theorem paired_model (w : List (Letter K)) (i : ℕ) : paired w i 0=model w (i+1) := by
  induction w generalizing i with
  | nil => exact beta_zero i
  | cons op w ih => cases op <;> simp only [paired,model,ih]

theorem append_hop (w : List (Letter K)) (g : K) (i j : ℕ) :
    paired (w++[.hop g]) i j=paired w i (j+1)/((j+1:ℕ):K)-g*paired w i j := by
  induction w generalizing i j with
  | nil => simp only [List.nil_append,paired,beta_hop]
  | cons op w ih =>
    cases op <;> simp only [List.cons_append,paired,ih] <;> ring

theorem append_mark (w : List (Letter K)) (x : K) (i j : ℕ) :
    paired (w++[.mark x]) i j= -(paired w i (j+1)-(1-x)*paired w i j) := by
  induction w generalizing i j with
  | nil =>
    simp only [List.nil_append,paired]
    linear_combination beta_mark (K:=K) i j
  | cons op w ih => cases op <;> simp only [List.cons_append,paired,ih] <;> ring

theorem paired_reverse (w : List (Letter K)) (i j : ℕ) :
    paired w i j=sign w*paired (reverse w) j i := by
  induction w generalizing i j with
  | nil => simpa only [paired,reverse,sign,one_mul] using beta_symm (K:=K) i j
  | cons op w ih =>
    cases op <;> simp only [paired,reverse,sign,append_hop,append_mark]
    · rw [ih (i+1) j,ih i j]
      ring
    · rw [ih (i+1) j,ih i j]
      ring

/-- For normalized scalar rooted-word models, reversing the word and
reflecting each clock produces exactly the parity of the number of
marks. This is a relation between scalar models over the original
field, not an order condition for an auxiliary tableau. -/
theorem model_reverse (w : List (Letter K)) :
    model w 1=sign w*model (reverse w) 1 := by
  simpa only [paired_model] using paired_reverse w 0 0

end RKResearch.Certified.Graded.ShiftedWords.Mirror
