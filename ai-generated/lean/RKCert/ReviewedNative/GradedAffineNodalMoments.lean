module

public import RKCert.ReviewedNative.GradedShiftedWordMoments
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Products of affine clock factors as original-tableau quadrature identities.
The slope need not be a unit, so clearing several denominators never needs
a division. For at most seven factors, 840 clears every ordinary moment. -/
namespace RKResearch.Certified.Graded.AffineNodal
open RKResearch FiniteRootedTree ShiftedWords
open scoped FiniteRootedTree Matrix
variable {K I : Type*} [Field K] [CharZero K] [Fintype I]
variable {A : Matrix I I K} {b : I → K} {p : ℕ}

def factors : List (K × K) → K → K
  | [], _ => 1
  | (n,d)::w, x => (d*x-n)*factors w x

def moment : List (K × K) → ℕ → K
  | [], k => 1/(k:K)
  | (n,d)::w, k => d*moment w (k+1)-n*moment w k

def cleared : List (K × K) → ℕ → K
  | [], k => ((840/k : ℕ):K)
  | (n,d)::w, k => d*cleared w (k+1)-n*cleared w k

theorem original_tree (o : HasOrder p A b) (w : List (K × K)) :
    ∀ t : FiniteRootedTree, (t.order:ℕ)+w.length≤p →
      ∑ i,b i*normTree A t i*factors w (nodes A i)=moment w (t.order:ℕ) := by
  induction w with
  | nil =>
    intro t paid
    have tr:=reading_normTree o [] t paid
    simpa only [factors,mul_one,moment,reading,row_apply,dotProduct,model] using tr
  | cons c w ih =>
    obtain ⟨n,d⟩:=c
    intro t paid
    have old:=ih t (by simp only [List.length_cons] at paid;omega)
    have nxt:=ih (t ◂ .leaf) (by
      simp only [order,PNat.add_coe,PNat.one_coe]
      simp only [List.length_cons] at paid
      omega)
    simp only [normTree_clock,diag_apply,order,PNat.add_coe,PNat.one_coe] at nxt
    calc
      _ = d*(∑ i,b i*(nodes A i*normTree A t i)*factors w (nodes A i))-
        n*(∑ i,b i*normTree A t i*factors w (nodes A i)) := by
          rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          simp only [factors]
          ring
      _ = _ := by rw [nxt,old];rfl

theorem cleared_eq (w : List (K × K)) (k : ℕ) (low : 0<k) (high : k+w.length≤8) :
    cleared w k=840*moment w k:=by
  induction w generalizing k with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at high
    interval_cases k <;> norm_num [cleared,moment]
  | cons c w ih =>
    obtain ⟨n,d⟩:=c
    simp only [List.length_cons] at high
    rw [cleared,moment,ih (k+1) (by omega) (by omega),ih k low (by omega)]
    ring

theorem support_obstruction (o : HasOrder 8 A b) (w : List (K × K)) (budget : w.length≤7)
    (support : ∀ i,b i=0 ∨ factors w (nodes A i)=0) : cleared w 1=0 := by
  have t:=original_tree o w .leaf (by simp only [order,PNat.one_coe];omega)
  simp only [normTree_leaf,Pi.one_apply,mul_one,order,PNat.one_coe] at t
  rw [cleared_eq w 1 (by decide) (by omega),←t,Finset.sum_eq_zero (fun i _ => mul_eq_zero.mpr (support i)),mul_zero]

end RKResearch.Certified.Graded.AffineNodal
