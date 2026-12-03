module

public import RKCert.ReviewedNative.SDIRK8BlindFiveMasses
public import RKCert.ReviewedNative.SDIRK8BlindMaskMomentModel
public import RKCert.ReviewedNative.FiveCardinalMassRecovery
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.BlindProducts
open ShiftedWords GradedPathHeight GradedPathHeight.Profile Bilateral Phases CubicReads FrontRead
open RearRead TwoSiteSquare Square BlindMask FiveCardinal MomentWindow
open scoped Matrix BigOperators
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin (s+1)) (Fin (s+1)) K}
variable {b : Fin (s+1)→K} {g : K}

def zThree (g x : K) := (3*x-g)/2
def Wread (g x : K) (k : ℕ) := (Rjet (scalar g) g x).m k/g^k
abbrev nu (F : Frame A b g) : Slot→K := (fun i=>b i*U F i) ∘ stage F
abbrev mu (F : Frame A b g) : Slot→K := (fun i=>b i*lateR F i) ∘ stage F
abbrev theta (F : Frame A b g) : Slot→K := (fun i=>b i*(lateR F i)^2) ∘ stage F
abbrev VR (g x : K) := Vread g x (zThree g x)

theorem absolute_third (F : Frame A b g) : zThree g (nodes A F.two)=nodes A F.three := by
  apply (div_eq_iff (by norm_num : (2:K)≠0)).mpr
  linear_combination -F.ordinary

theorem measured_W (F : Frame A b g) (o : HasOrder 8 A b) (k : ℕ) (hk : k≤4) :
    Wread g (nodes A F.two) k=∑ i,b i*lateR F i*rear A g i^k := by
  have jet:=scaled_four_rear (paid o g) g (nodes A F.two)
  rw [late_exact] at jet
  have a:=jet.moments k hk
  change _=(40320:K)^2*(∑ i,late F i*b i*(rearShift A g i)^k) at a
  rw [Wread,a,div_eq_mul_inv,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  change _=b i*((40320:K)^2*late F i)*(rearShift A g i/g)^k
  rw [div_pow,div_eq_mul_inv]
  ring

theorem measured_V (F : Frame A b g) (o : HasOrder 8 A b) (k : ℕ) (hk : k≤3) :
    VR g (nodes A F.two) k=∑ i,b i*U F i*rear A g i^k := by
  unfold VR
  rw [absolute_third F]
  exact mask_moments o g _ _ k hk

/-- The three kinds of individual masses supply the entire finite
moment interface. The putative fourth moment of U is not paid. -/
theorem actual_paid (F : Frame A b g) (o : HasOrder 8 A b) (w : s+1≤10)
    (lo : A.IsLowerTriangular) (nz : g≠0) (hd : ∀ i,A i i=g) (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i)
    (off : ∀ i,b i*D2 A i=0) :
    Paid (rear A g F.five) (rear A g F.four) (rear A g F.p) (rear A g F.q) (mu F) (nu F) (theta F)
      (Wread g (nodes A F.two)) (VR g (nodes A F.two)) (Ksquare g (nodes A F.two) 0)
      (Ksquare g (nodes A F.two) 1) := by
  have s0:=(true_rear_pair F o w lo nz hd).2.2.2.2
  obtain ⟨r,m,q⟩:=supports_three F o w lo nz hd short off
  refine ⟨?_,?_,?_,?_⟩
  · intro k h
    rw [measured_W F o k h]
    exact (sample_original F _ r s0 k).symm
  · intro k h
    rw [measured_V F o k (by omega)]
    exact sample_original F _ m s0 k
  · rw [←physical_square o g (nodes A F.two) 0 (by decide)]
    exact (sample_original F _ q s0 0).symm
  · rw [←physical_square o g (nodes A F.two) 1 (by decide)]
    exact (sample_original F _ q s0 1).symm

end RKResearch.Certified.Graded.IntegralWord.Delayed.BlindProducts
