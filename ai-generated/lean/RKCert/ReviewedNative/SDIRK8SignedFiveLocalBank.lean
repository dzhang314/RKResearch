module

public import RKCert.ReviewedNative.SDIRK8SignedFiveCalibration00
public import RKCert.ReviewedNative.SDIRK8SignedFiveCalibration01
public import RKCert.ReviewedNative.SDIRK8SignedFiveCalibration02
public import RKCert.ReviewedNative.SDIRK8SignedFiveCalibration03
public import RKCert.ReviewedNative.SDIRK8SignedFiveCalibration04
public import RKCert.ReviewedNative.SDIRK8SignedFiveCalibration05
public import RKCert.ReviewedNative.SDIRK8SignedFiveCalibration06
public import RKCert.ReviewedNative.SDIRK8SignedFiveCalibration07
public import RKCert.ReviewedNative.SDIRK8SignedFiveCalibration08
public import RKCert.ReviewedNative.SDIRK8SignedFiveCalibration09
public import RKCert.ReviewedNative.SDIRK8SignedFiveCalibration10
public import RKCert.ReviewedNative.SDIRK8SignedFiveCalibration11
public import RKCert.ReviewedNative.SDIRK8SignedFiveCalibration12
public import RKCert.ReviewedNative.SDIRK8SevenNodalSites
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
open IntegerPolyRootReplay FiveSiteCardinal ShiftedWords RearRead CubicReads
open GradedPathHeight GradedPathHeight.Profile
open RKCert.Portable.SDIRK8DepthSevenRealDiagonals
variable {K : Type*} [Field K] [CharZero K]

def y (g : K) (i : Fin 5) := (yAtom i).value g
def nu (g : K) (i : Fin 5) := (nuAtom i).value g
def ratio (g : K) (i : Fin 5) := (rAtom i).value g

theorem distinct_sites (g : K) (rt : eval d42 g=0) : Function.Injective (y g) := by
  intro i j eq
  fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (by
    first | exact gap01 g rt eq | exact gap01 g rt eq.symm | exact gap02 g rt eq | exact gap02 g rt eq.symm | exact gap03 g rt eq | exact gap03 g rt eq.symm | exact gap04 g rt eq | exact gap04 g rt eq.symm | exact gap12 g rt eq | exact gap12 g rt eq.symm | exact gap13 g rt eq | exact gap13 g rt eq.symm | exact gap14 g rt eq | exact gap14 g rt eq.symm | exact gap23 g rt eq | exact gap23 g rt eq.symm | exact gap24 g rt eq | exact gap24 g rt eq.symm | exact gap34 g rt eq | exact gap34 g rt eq.symm )

theorem live_mass (g : K) (rt : eval d42 g=0) (i : Fin 5) : nu g i≠0 := by
  fin_cases i
  · exact live0 g rt
  · exact live1 g rt
  · exact live2 g rt
  · exact live3 g rt
  · exact live4 g rt

theorem bank_conditions (g : K) (rt : eval d42 g=0) :
    (∀ k,k≤4→moment (nu g) (y g) k=FivePrefix.M g k) ∧
    (∀ k,k≤2→moment (fun i=>nu g i*ratio g i) (y g) k=0) ∧
    ratio g 0=g^2 ∧ ratio g 1=firstQuadratic g (y g 1) := by
  refine ⟨?_,?_,firstHead g rt,secondHead g rt⟩
  · intro k lim
    have cases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4:=by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl
    · exact mass0 g rt
    · exact mass1 g rt
    · exact mass2 g rt
    · exact mass3 g rt
    · exact mass4 g rt
  · intro k lim
    have cases : k=0 ∨ k=1 ∨ k=2:=by omega
    rcases cases with rfl|rfl|rfl
    · exact orth0 g rt
    · exact orth1 g rt
    · exact orth2 g rt

variable {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}
variable {D : Profile (edgeMatrix A g) b 7}

/-- On any actual five-singleton suffix, the literal ordinary weights and
three-hop column are individually nonzero, and the original signed quadratic
is the tabulated multiple of the literal weight at each of those five sites. -/
theorem true_five_local_bank (o : HasOrder 8 A b) (w : s≤10) (low : A.IsLowerTriangular)
    (nz : g≠0) (hd : ∀ i,A i i=g) (tail : Fin 5→Fin s) (sing : ∀ j,D.Alone (7-j.val) (tail j)) :
    eval d42 g=0 ∧ (∀ i,1-nodes A (tail i)=y g i) ∧ suffixMass A g b tail=nu g ∧
    ∀ i,b (tail i)≠0 ∧ suffixTriple A g (tail i)≠0 ∧ signedSecond A b (tail i)=b (tail i)*ratio g i := by
  obtain ⟨rt,sites⟩:=Seven.suffix_sites o w low nz hd tail sing
  have sc : (carrierScale.natAbs:K)=(carrierScale:K):=by norm_num [carrierScale]
  have nzsc : (carrierScale:K)≠0:=by exact_mod_cast (by decide : carrierScale≠0)
  have sy (i) : 1-nodes A (tail i)=y g i:=by
    change _=eval (clockNum i) g/(carrierScale.natAbs:K)
    rw [sc]
    apply (eq_div_iff nzsc).2
    have site:=sites i
    dsimp only [Seven.ordinary] at site
    linear_combination -site
  obtain ⟨a,c,h⟩:=bank_conditions g rt
  obtain ⟨m,d⟩:=normalize_suffix o w low nz hd tail sing (y g) (nu g) (ratio g) sy
    (distinct_sites g rt) (live_mass g rt) a c h
  refine ⟨rt,sy,m,fun i=>⟨?_,?_,d i⟩⟩
  · intro zero
    apply live_mass g rt i
    rw [←m]
    simp only [suffixMass,zero,zero_mul,mul_zero]
  · intro zero
    apply live_mass g rt i
    rw [←m]
    simp only [suffixMass,zero,mul_zero]

end RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
