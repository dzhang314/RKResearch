module

public import RKCert.ReviewedNative.GradedShiftedSquareTrace
public import RKCert.ReviewedNative.SDIRK8BlindMaskReads
public import RKCert.ReviewedNative.GradedFiveJetWords
import Mathlib.Tactic.Ring

@[expose] public section
/-! The two square moments of the true delayed column, before
specializing the diagonal or any of the four middle clocks. -/
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.BlindProducts
open ShiftedWords ShiftedProbes GradedPathHeight GradedPathHeight.Decorations GradedPathHeight.Wedges
open BlindMask Square
open scoped Matrix BigOperators
variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]

def rcol (A : Matrix I I K) (b : I→K) (g x : K) :=
  ((40320:K)^2) • rightBank (edgeMatrix A g) (nodes A) b x
def coeff0 (g : K) := 40320*scalar g (run3++run4)
def coeff1 (g x : K) := 40320*scalar g (from2 x++run4)
def cutWord (g x : K) := (from2 x).map (markCode g)
def tallWord (g : K) := (run3 : List (Option K)).map (markCode g)
def signedWord (g : K) (k : ℕ) := (List.replicate k (some (1-g))).map (markCode g)
def Ksquare (g x : K) (k : ℕ) := (-g⁻¹)^k*
  squareTrace (coeff0 g) (coeff1 g x) (cutWord g x) (tallWord g) (signedWord g k)

theorem rcol_exact [CharZero K] {A : Matrix I I K} {b : I→K} (o : HasOrder 8 A b) (g x : K) :
    rcol A b g x=coeff0 g • run A (cutWord g x) 1-coeff1 g x • run A (tallWord g) 1 := by
  have e0:=paid o g (run3++run4) (by change 7≤7;decide)
  have e1:=paid o g (from2 x++run4) (by change 7≤7;decide)
  rw [cross_read] at e0 e1
  unfold coeff0 coeff1 cutWord tallWord
  rw [e0,e1,run_column,run_column]
  funext i
  simp only [rcol,rightBank,columnWedge,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- A signed dimensionless mark is a paid ordinary clock mark, scaled
on the outside.  Multiplicity counts the actual number of marks. -/
theorem weighted_rear (A : Matrix I I K) (b v : I→K) (g : K) (k : ℕ) :
    (∑ i,b i*v i*rear A g i^k)=(-g⁻¹)^k*reading A b (signedWord g k) v := by
  rw [signedWord,physical_code]
  simp only [dotProduct,column_marks,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have eq : rear A g i=(-g⁻¹)*(nodes A i-(1-g)):=by unfold rear;rw [div_eq_mul_inv];ring
  rw [eq,mul_pow]
  ring

/-- Original order-eight moments of the square of the unnormalized
actual delayed bank.  The two grade-three words use six places; at most
one further mark fits in the remaining grade. -/
theorem physical_square [CharZero K] {A : Matrix I I K} {b : I→K} (o : HasOrder 8 A b)
    (g x : K) (k : ℕ) (hk : k≤1) :
    (∑ i,b i*(rcol A b g x i)^2*rear A g i^k)=Ksquare g x k := by
  simp only [pow_two]
  change (∑ i,b i*((rcol A b g x*rcol A b g x) i)*rear A g i^k)=_
  rw [weighted_rear A b (rcol A b g x*rcol A b g x) g k]
  unfold Ksquare
  rw [rcol_exact o]
  congr 1
  apply square_trace o _ _ _ _ _ 3 (by change 3≤3;decide) (by change 3≤3;decide)
  simpa only [signedWord,List.length_map,List.length_replicate] using (show 1+3+3+k≤8 by omega)

end RKResearch.Certified.Graded.IntegralWord.Delayed.BlindProducts
