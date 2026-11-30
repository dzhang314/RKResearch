module

public import D13WeightedFold
public import D13WeightedPoly

@[expose] public section

namespace RKResearch.Certified.Graded.DIRK13Tail

open D13RationalRoot RKResearch.Certified.Graded.DIRK13Density Polynomial
open RKResearch.Certified.Graded.DIRK13Hermite
open DIRK13Hermite.LiteralFold
open D13RationalRoot.PhysicalIntervals (feature_real)
open scoped Matrix Polynomial BigOperators

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

def physG (x : V8) (r : Fin 4→ℝ) : V10 := newWeight x r*newG
def physH (x : V8) (r : Fin 4→ℝ) : V10 := newWeight x r*newH x r
def physW (x : V8) (r : Fin 4→ℝ) (j : Nat) : V10 := newWeight x r*(newX x r)^j

def uncorrected (x : V8) (r : Fin 4→ℝ) (T : M10) : M10 :=
  weightedTranspose (s x) (newWeight x r) T

def physDef (x : V8) (r : Fin 4→ℝ) (N : M10) (j : Nat) : V10 :=
  mat N.transpose (physW x r j)-((j+1:ℕ):ℝ)⁻¹ • physW x r (j+1)

def weightedTag (x : V8) (r : Fin 4→ℝ) (j : Nat) : V10 := newWeight x r*actualFeature x r j

theorem weighted_read (x : V8) (hx : InRootBox x) {r : Fin 4→ℝ} (Rt : TightDensityRoots r)
    {T : M10} (S : ActualReverseReads x r T) (j : Fin 9) :
    mat (uncorrected x r T).transpose (weightedTag x r j.val)=
    (s x) • (newWeight x r*(fun i=>readTarget x r i j.val)) := by
  unfold uncorrected weightedTag
  rw [weightedTranspose_read _ _ (newWeight_live x r hx Rt)]
  have h : mat T (actualFeature x r j.val)=(fun i=>readTarget x r i j.val) := funext fun i=>S.reads i j
  rw [h]

theorem physDef_target (x : V8) (hx : InRootBox x) {r : Fin 4→ℝ} (Rt : TightDensityRoots r)
    {T : M10} (S : ActualReverseReads x r T) (j : Fin 6) :
    physDef x r (uncorrected x r T) j.val =
      (s x)^(j.val+1) • (gSc j • physG x r+
        physH x r*(fun i=>hSc (k x) (newY x r i) j)) := by
  have sc := newX_scale x r (newScale_ne x hx)
  have A : physW x r j.val=(s x)^j.val • weightedTag x r j.val := by
    funext i
    simp only [physW,weightedTag,actualFeature,feature_real,ite_eq_left j.isLt,Pi.mul_apply,
      Pi.pow_apply,Pi.smul_apply,smul_eq_mul,sc,mul_pow]
    ring
  have P := weighted_read x hx Rt S (j.castLE (by decide : 6≤9))
  simp only [Fin.val_castLE] at P
  rw [physDef,A,map_smul,P]
  funext i
  simp only [readTarget,target,dite_eq_left j.isLt,Fin.val_castLE,physW,physG,physH,Pi.mul_apply,
    Pi.add_apply,Pi.sub_apply,Pi.pow_apply,Pi.smul_apply,smul_eq_mul,sc,mul_pow,div_eq_mul_inv]
  rw [pow_succ (s x) j.val]
  ring

theorem phys_local_G (x : V8) (r : Fin 4→ℝ) (hn : s x≠0) :
    newX x r*physG x r=(s x) • physG x r := by
  funext i
  simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,physG,newX_scale x r hn]
  fin_cases i <;> norm_num [newY,newG] <;> ring

private theorem g_action (x : V8) (hx : InRootBox x) {r : Fin 4→ℝ} (Rt : TightDensityRoots r)
    {T : M10} (S : ActualReverseReads x r T) :
    mat (uncorrected x r T).transpose (physG x r)=(s x/2) • physG x r+(s x) • physH x r := by
  have p : physG x r=weightedTag x r 6 := by
    funext i
    simp [physG,weightedTag,actualFeature,feature_real]
  have E : mat (uncorrected x r T).transpose (weightedTag x r 6) =
      (s x) • (newWeight x r*(fun i=>readTarget x r i 6)) :=
    weighted_read x hx Rt S (6:Fin 9)
  rw [p,E,←p]
  funext i
  simp only [readTarget,target,physG,physH,Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  norm_num
  ring

private theorem h_action (x : V8) (hx : InRootBox x) {r : Fin 4→ℝ} (Rt : TightDensityRoots r)
    {T : M10} (S : ActualReverseReads x r T) :
    mat (uncorrected x r T).transpose (physH x r)=
      (s x*(-329/180)) • physH x r+(11/9:ℝ) • (newX x r*physH x r) := by
  have p : physH x r=weightedTag x r 7 := by
    funext i
    simp [physH,weightedTag,actualFeature,feature_real]
  have E : mat (uncorrected x r T).transpose (weightedTag x r 7) =
      (s x) • (newWeight x r*(fun i=>readTarget x r i 7)) :=
    weighted_read x hx Rt S (7:Fin 9)
  rw [p,E,←p]
  funext i
  simp only [readTarget,target,physH,Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    newX_scale x r (newScale_ne x hx)]
  norm_num [QAt]
  ring

private theorem YH_action (x : V8) (hx : InRootBox x) {r : Fin 4→ℝ} (Rt : TightDensityRoots r)
    {T : M10} (S : ActualReverseReads x r T) :
    mat (uncorrected x r T).transpose (newX x r*physH x r)=
      (s x)^2 • (physH x r*(fun i=>RAt (k x) (newY x r i))) := by
  have p : newX x r*physH x r=(s x) • weightedTag x r 8 := by
    funext i
    simp [physH,weightedTag,actualFeature,feature_real,newX_scale x r (newScale_ne x hx)]
    ring
  have E : mat (uncorrected x r T).transpose (weightedTag x r 8) =
      (s x) • (newWeight x r*(fun i=>readTarget x r i 8)) :=
    weighted_read x hx Rt S (8:Fin 9)
  rw [p,map_smul,E]
  funext i
  simp only [readTarget,target,physH,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
  norm_num
  ring

/-- The actual signed weighted transpose gives all three non-scalar
physical reverse laws, including the affine (not just cubic) H law. -/
theorem uncorrected_laws (x : V8) (hx : InRootBox x) {r : Fin 4→ℝ} (Rt : TightDensityRoots r)
    {T : M10} (S : ActualReverseReads x r T) :
    ProbeLaws (uncorrected x r T) (physG x r) (physH x r) (newX x r) where
  localG := ⟨s x,phys_local_G x r (newScale_ne x hx)⟩
  aG := by
    rw [g_action x hx Rt S]
    apply (P8 _ _).add_mem
    · exact (P8 _ _).smul_mem _ (Submodule.subset_span (by simp))
    · exact (P8 _ _).smul_mem _ (Submodule.subset_span (by simp))
  affineH := ⟨s x*(-329/180),11/9,h_action x hx Rt S⟩
  aYH := by
    rw [YH_action x hx Rt S]
    apply (P6 _ _ _).smul_mem
    exact RAt_weighted (k x) (s x) (newScale_ne x hx) _ _ _ _ (newX_scale x r (newScale_ne x hx))

private theorem hcoef_const (x : V8) (r : Fin 4→ℝ) :
    physH x r*(fun i=>hSc (k x) (newY x r i) (3:Fin 6))=lambdaH • physH x r := by
  funext i
  change physH x r i*lambdaH=lambdaH*physH x r i
  ring

theorem uncorrected_scalar (x : V8) (hx : InRootBox x) {r : Fin 4→ℝ} (Rt : TightDensityRoots r)
    {T : M10} (S : ActualReverseReads x r T) :
    ReadLaws (physG x r) (physH x r) (newX x r) (physDef x r (uncorrected x r T)) where
  d0 := by
    have e := physDef_target x hx Rt S 0
    change physDef x r (uncorrected x r T) 0 =
      (s x)^1 • ((0:ℝ) • physG x r+physH x r*(0:V10)) at e
    simpa using e
  d1 := by
    have e := physDef_target x hx Rt S 1
    change physDef x r (uncorrected x r T) 1 =
      (s x)^2 • ((0:ℝ) • physG x r+physH x r*(0:V10)) at e
    simpa using e
  d2 := by
    have e := physDef_target x hx Rt S 2
    change physDef x r (uncorrected x r T) 2 = (s x)^3 • ((1:ℝ) • physG x r+physH x r*0) at e
    rw [e,mul_zero,add_zero,one_smul]
    exact (P9 _).smul_mem _ (Submodule.subset_span (by simp))
  d3 := by
    have e := physDef_target x hx Rt S 3
    change physDef x r (uncorrected x r T) 3 =
      (s x)^4 • ((3/2:ℝ) • physG x r+physH x r*(fun i=>hSc (k x) (newY x r i) 3)) at e
    rw [e,hcoef_const]
    apply (P8 _ _).smul_mem
    exact (P8 _ _).add_mem ((P8 _ _).smul_mem _ (Submodule.subset_span (by simp)))
      ((P8 _ _).smul_mem _ (Submodule.subset_span (by simp)))
  d4 := by
    have e := physDef_target x hx Rt S 4
    change physDef x r (uncorrected x r T) 4 =
      (s x)^5 • ((9/5:ℝ) • physG x r+physH x r*(fun i=>PAt (k x) (newY x r i))) at e
    rw [e]
    apply (P7 _ _ _).smul_mem
    apply (P7 _ _ _).add_mem ((P7 _ _ _).smul_mem _ (Submodule.subset_span (by simp)))
    exact PAt_weighted (k x) (s x) (newScale_ne x hx) _ _ _ _ (newX_scale x r (newScale_ne x hx))
  d5 := by
    have e := physDef_target x hx Rt S 5
    change physDef x r (uncorrected x r T) 5 =
      (s x)^6 • ((2:ℝ) • physG x r+physH x r*(fun i=>CAt (k x) (newY x r i))) at e
    rw [e]
    apply (P6 _ _ _).smul_mem
    apply (P6 _ _ _).add_mem ((P6 _ _ _).smul_mem _ (Submodule.subset_span (by simp)))
    exact CAt_weighted (k x) (s x) (newScale_ne x hx) _ _ _ _ (newX_scale x r (newScale_ne x hx))

#print axioms physDef_target
#print axioms uncorrected_laws
#print axioms uncorrected_scalar

end
end RKResearch.Certified.Graded.DIRK13Tail
