module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentWord
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! First-order read of any homogeneous reciprocal word. This pays the
extra factor in both head-zero charts without coefficient tables:
all higher terms carry an exact factor x². -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open SmallProjectiveCubicCut

variable {R : Type*} [CommRing R]

def normalizedMark (x : R) : Option R→Option (Pair R)
  | none=>none
  | some a=>some ⟨a,x⟩

def wordConstant : List (Option R)→R
  | []=>1
  | none::w=>-wordConstant w
  | some a::w=>(-a)*wordConstant w

def wordLinear : List (Option R)→ℕ→R
  | [],_=>0
  | none::w,j=>wordConstant w-wordLinear w j
  | some a::w,j=>(j+1:ℕ)*wordConstant w-a*wordLinear w j

/-- Exact first-order expansion, for arbitrary terminal sequence and
any length. Only the actual terminal sequence's first two values enter
the constant and linear terms. -/
theorem reciprocal_word_first (x : R) (w : List (Option R)) (f : ℕ→R) (j : ℕ) :
    ∃ q : R,reciprocalApply x (w.map (normalizedMark x)) f j=
      wordConstant w*f j+x*wordLinear w j*f (j+1)+x^2*q := by
  induction w generalizing j with
  | nil=>
    refine ⟨0,?_⟩
    simp [reciprocalApply,wordConstant,wordLinear]
  | cons o w ih=>
    obtain ⟨q0,h0⟩:=ih j
    obtain ⟨q1,h1⟩:=ih (j+1)
    cases o with
    | none=>
      refine ⟨wordLinear w (j+1)*f (j+1+1)+x*q1-q0,?_⟩
      simp only [List.map_cons,normalizedMark,reciprocalApply,wordConstant,wordLinear]
      rw [h0,h1]
      ring
    | some a=>
      refine ⟨(j+1:ℕ)*(wordLinear w (j+1)*f (j+1+1)+x*q1)-a*q0,?_⟩
      simp only [List.map_cons,normalizedMark,reciprocalApply,wordConstant,wordLinear]
      rw [h0,h1]
      ring

def inverseSum (iv : R→R) : List (Option R)→R
  | []=>0
  | none::w=>1+inverseSum iv w
  | some a::w=>iv a+inverseSum iv w

theorem wordLinear_zero (w : List (Option R)) (iv : R→R)
    (live : ∀ a,some a∈w→a*iv a=1) :
    wordLinear w 0=-wordConstant w*inverseSum iv w := by
  induction w with
  | nil=>simp [wordLinear,wordConstant,inverseSum]
  | cons o w ih=>
    have rest : ∀ a,some a∈w→a*iv a=1 :=
      fun a h=>live a (List.mem_cons.mpr (Or.inr h))
    have read:=ih rest
    cases o with
    | none=>
      simp only [wordLinear,wordConstant,inverseSum,read]
      ring
    | some a=>
      have ai : a*iv a=1:=live a (by simp)
      simp only [wordLinear,wordConstant,inverseSum,read,Nat.zero_add,Nat.cast_one,one_mul]
      linear_combination -wordConstant w*ai

/-- At index zero, all first-order shift weights equal one. A unit
mark word therefore has the common inverse-sum factor in its leading
coefficient. No field inverse is used in the statement. -/
theorem reciprocal_word_first_factored (x : R) (w : List (Option R)) (f : ℕ→R) (iv : R→R)
    (live : ∀ a,some a∈w→a*iv a=1) :
    ∃ q : R,reciprocalApply x (w.map (normalizedMark x)) f 0=
      wordConstant w*(f 0-x*inverseSum iv w*f 1)+x^2*q := by
  obtain ⟨q,hq⟩:=reciprocal_word_first x w f 0
  refine ⟨q,?_⟩
  rw [wordLinear_zero w iv live] at hq
  linear_combination hq

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
