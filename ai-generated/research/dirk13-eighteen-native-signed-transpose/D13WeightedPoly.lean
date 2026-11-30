module

public import D13ReverseLiteral
public import RKCert.ReviewedNative.DIRK13HermiteProbes
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace RKResearch.Certified.Graded.DIRK13Tail

open RKResearch.Certified.Graded.DIRK13Hermite
open scoped Matrix
noncomputable section
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

variable {ι : Type*}
local notation "V" => (ι→ℝ)

theorem affine_span (G H y : V) (a b : ℝ) : a • H+b • (y*H)∈P7 G H y := by
  exact (P7 G H y).add_mem ((P7 G H y).smul_mem _ (Submodule.subset_span (by simp)))
    ((P7 G H y).smul_mem _ (Submodule.subset_span (by simp)))

theorem cubic_span (G H y : V) (a b c d : ℝ) :
    a • H+b • (y*H)+c • (y^2*H)+d • (y^3*H)∈P6 G H y := by
  have h0 : H∈P6 G H y := Submodule.subset_span (by simp)
  have h1 : y*H∈P6 G H y := Submodule.subset_span (by simp)
  have h2 : y^2*H∈P6 G H y := Submodule.subset_span (by simp)
  have h3 : y^3*H∈P6 G H y := Submodule.subset_span (by simp)
  exact (P6 G H y).add_mem
    ((P6 G H y).add_mem ((P6 G H y).add_mem ((P6 G H y).smul_mem _ h0)
      ((P6 G H y).smul_mem _ h1)) ((P6 G H y).smul_mem _ h2)) ((P6 G H y).smul_mem _ h3)


theorem PAt_weighted (K s : ℝ) (sn : s≠0) (G H Y y : V) (scale : ∀ i, y i=s*Y i) :
    H*(fun i=>PAt K (Y i))∈P7 G H y := by
  have E : H*(fun i=>PAt K (Y i))=((-272:ℝ)/125) • H + (((16:ℝ)/125)/s^1) • (y*H) := by
    funext i
    simp only [Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.pow_apply,scale]
    unfold PAt
    field_simp [sn] <;> ring
  rw [E]
  exact affine_span _ _ _ _ _

theorem CAt_weighted (K s : ℝ) (sn : s≠0) (G H Y y : V) (scale : ∀ i, y i=s*Y i) :
    H*(fun i=>CAt K (Y i))∈P6 G H y := by
  have E : H*(fun i=>CAt K (Y i))=(((-128061684685626:ℝ)/21183604422175)+((-31258716432384:ℝ)/46603929728785)*K) • H + ((((2219036597244076:ℝ)/529590110554375)+((15629358216192:ℝ)/9320785945757)*K)/s^1) • (y*H) + ((((-65235732091078:ℝ)/21183604422175)+((-64431231830016:ℝ)/46603929728785)*K)/s^2) • (y^2*H) + ((((18039059310316:ℝ)/21183604422175)+((318966494208:ℝ)/847344176887)*K)/s^3) • (y^3*H) := by
    funext i
    simp only [Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.pow_apply,scale]
    unfold CAt
    field_simp [sn] <;> ring
  rw [E]
  exact cubic_span _ _ _ _ _ _ _

theorem RAt_weighted (K s : ℝ) (sn : s≠0) (G H Y y : V) (scale : ∀ i, y i=s*Y i) :
    H*(fun i=>RAt K (Y i))∈P6 G H y := by
  have E : H*(fun i=>RAt K (Y i))=(((-115273511956043:ℝ)/76260975919830)+((-5207524188160:ℝ)/27962357837271)*K) • H + ((((202525384930187:ℝ)/381304879599150)+((13018810470400:ℝ)/27962357837271)*K)/s^1) • (y*H) + ((((2706749457977:ℝ)/16946883537740)+((-10733876387840:ℝ)/27962357837271)*K)/s^2) • (y^2*H) + ((((180085151895:ℝ)/1694688353774)+((265690009600:ℝ)/2542032530661)*K)/s^3) • (y^3*H) := by
    funext i
    simp only [Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.pow_apply,scale]
    unfold RAt
    field_simp [sn] <;> ring
  rw [E]
  exact cubic_span _ _ _ _ _ _ _

end
end RKResearch.Certified.Graded.DIRK13Tail
