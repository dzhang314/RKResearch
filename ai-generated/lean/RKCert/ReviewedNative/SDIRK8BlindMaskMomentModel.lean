module

public import RKCert.ReviewedNative.SDIRK8BlindMaskReads
public import RKCert.ReviewedNative.FiveCardinalMomentGrid
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.BlindProducts
open FiveCardinal ShiftedWords BlindMask
open scoped Matrix BigOperators
variable {I K : Type*} [Fintype I] [Field K]

def absU (g x z s : K) :=
  let h:=(s-g)/g
  (h^2-2*h-1)*(h-(x-g)/g)*(h-(z-g)/g)
def markList (g x z : K) (m k : ℕ) :=
  List.replicate m g ++ [x,z] ++ List.replicate k (1-g)
def markModel (w : List K) := model (w.map Letter.mark) 1
def Vterm (g x z : K) (m k : ℕ) := (-g⁻¹)^k*(g⁻¹)^(m+2) * markModel (markList g x z m k)
def Vread (g x z : K) (k : ℕ) := Vterm g x z 2 k-2*Vterm g x z 1 k-Vterm g x z 0 k

theorem marks_on_stage (A : Matrix I I K) (b v : I→K) (w : List K) :
    reading A b (w.map Letter.mark) v=∑ i,b i*v i*hull (nodes A i) w := by
  induction w generalizing v with
  | nil=>simp only [List.map_nil,reading,row_apply,dotProduct,hull,mul_one]
  | cons a w ih=>
    change reading A b (w.map Letter.mark) (act A (.mark a) v)=_
    rw [ih]
    apply Finset.sum_congr rfl
    intro i _
    change b i*(nodes A i*v i-a*v i)*_=b i*v i*((nodes A i-a)*_)
    ring

theorem mark_paid [CharZero K] {A : Matrix I I K} {b : I→K} {p : ℕ} (o : HasOrder p A b)
    (w : List K) (h : 1+w.length≤p) : markModel w=∑ i,b i*hull (nodes A i) w := by
  have e:=reading_one o (w.map Letter.mark) (by simpa only [List.length_map] using h)
  rw [marks_on_stage] at e
  simpa only [markModel,Pi.one_apply,mul_one] using e.symm

theorem hull_append (s : K) (a b : List K) : hull s (a++b)=hull s a*hull s b := by
  induction a with
  | nil=>simp only [List.nil_append,hull,one_mul]
  | cons t a ih=>simp only [List.cons_append,hull,ih,mul_assoc]

theorem hull_replicate (s z : K) (n : ℕ) : hull s (List.replicate n z)=(s-z)^n := by
  induction n with
  | zero=>simp only [List.replicate_zero,hull,pow_zero]
  | succ n ih=>rw [List.replicate_succ,hull,ih,pow_succ,mul_comm]

theorem term_paid [CharZero K] {A : Matrix I I K} {b : I→K} (o : HasOrder 8 A b)
    (g x z : K) (m k : ℕ) (h : m+k≤5) :
    Vterm g x z m k=∑ i,b i*(nodes A i-g)^m*(nodes A i-x)*(nodes A i-z)*
      (nodes A i-(1-g))^k*((-g⁻¹)^k*(g⁻¹)^(m+2)) := by
  unfold Vterm
  have budget : 1+(markList g x z m k).length≤8:=by
    simp only [markList,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
    omega
  rw [mark_paid o _ budget,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [markList,hull_append,hull_replicate,hull,mul_one]
  ring

/-- The fourth mark is deliberately *not* asserted. Vread g x z 4
is a scalar reference, available for the later cardinal calculation. -/
theorem mask_moments [CharZero K] {A : Matrix I I K} {b : I→K} (o : HasOrder 8 A b)
    (g x z : K) (k : ℕ) (h : k≤3) :
    Vread g x z k=∑ i,b i*absU g x z (nodes A i)*rear A g i^k := by
  simp only [Vread,term_paid o g x z 2 k (by omega),term_paid o g x z 1 k (by omega),
    term_paid o g x z 0 k (by omega),Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have v : rear A g i=(-g⁻¹)*(nodes A i-(1-g)):=by unfold rear; rw [div_eq_mul_inv];ring
  rw [v,mul_pow]
  simp only [absU,div_eq_mul_inv,Nat.reduceAdd,pow_zero]
  ring

end RKResearch.Certified.Graded.IntegralWord.Delayed.BlindProducts
