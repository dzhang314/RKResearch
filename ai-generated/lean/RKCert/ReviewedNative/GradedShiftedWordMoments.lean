module

public import RKCert.ReviewedNative.GradedColumns

@[expose] public section

/-! A list contains operations in physical input-to-output order.
On any true rooted tree, adjoining a unary root raises size and costs
its old tree order. Adjoining a leaf to the root only raises size.
Linearity therefore gives a common exact scalar reading for every
paid sequence of shifted tableau or shifted clock operations. -/
namespace RKResearch.Certified.Graded.ShiftedWords
open RKResearch FiniteRootedTree
open scoped FiniteRootedTree Matrix
variable {I K : Type*} [Fintype I] [Field K]

inductive Letter (K : Type*) where
  | hop (s : K)
  | mark (s : K)

def act (A : Matrix I I K) : Letter K → (I→K) →ₗ[K] (I→K)
  | .hop g => mat A-g • LinearMap.id
  | .mark z => Graded.diag (nodes A)-z • LinearMap.id

def reading (A : Matrix I I K) (b : I→K) : List (Letter K) → (I→K) →ₗ[K] K
  | [] => row b
  | o::w => (reading A b w).comp (act A o)

def model : List (Letter K) → ℕ → K
  | [], n => 1/(n:K)
  | .hop g :: w, n => model w (n+1)/(n:K)-g*model w n
  | .mark z :: w, n => model w (n+1)-z*model w n

section Ordinary
variable [CharZero K] {A : Matrix I I K} {b : I→K} {p : ℕ}

/-- The actual ordinary order budget is one input tree plus the number
of operations, including every scalar shift. -/
theorem reading_normTree (ho : HasOrder p A b) (w : List (Letter K)) :
    ∀ t : FiniteRootedTree,(t.order:ℕ)+w.length≤p →
      reading A b w (normTree A t)=model w (t.order:ℕ) := by
  induction w with
  | nil =>
    intro t budget
    have nz : ((t.order:ℕ):K)≠0 := Nat.cast_ne_zero.mpr (ne_of_gt t.order.property)
    have h := probe_normTree ho t 0 (by simpa using budget)
    apply (eq_div_iff nz).2
    simpa only [reading,probe,Nat.zero_add,pow_zero,mul_one,mul_comm] using h
  | cons o w ih =>
    intro t budget
    have base := ih t (by simp only [List.length_cons] at budget; omega)
    cases o with
    | hop g =>
      have h := ih (.leaf ◂ t) (by
        simp only [List.length_cons] at budget
        simp only [order,PNat.add_coe,PNat.one_coe]
        omega)
      have nz : ((t.order:ℕ):K)≠0 := Nat.cast_ne_zero.mpr (ne_of_gt t.order.property)
      have unary : reading A b w (mat A (normTree A t))=model w ((t.order:ℕ)+1)/(t.order:ℕ) := by
        apply (eq_div_iff nz).2
        rw [normTree_unary,map_smul,smul_eq_mul] at h
        simpa only [order,PNat.add_coe,PNat.one_coe,Nat.add_comm 1,mul_comm] using h
      change reading A b w (mat A (normTree A t)-g • normTree A t)=_
      rw [map_sub,map_smul,smul_eq_mul,base,unary]
      rfl
    | mark z =>
      have h := ih (t ◂ .leaf) (by
        simp only [List.length_cons] at budget
        simp only [order,PNat.add_coe,PNat.one_coe]
        omega)
      rw [normTree_clock] at h
      change reading A b w (Graded.diag (nodes A) (normTree A t)-z • normTree A t)=_
      rw [map_sub,map_smul,smul_eq_mul,base,h]
      simp only [model,order,PNat.add_coe,PNat.one_coe]

theorem reading_one (ho : HasOrder p A b) (w : List (Letter K)) (paid : 1+w.length≤p) :
    reading A b w 1=model w 1 := by
  simpa only [normTree_leaf,order,PNat.one_coe] using reading_normTree ho w .leaf paid

end Ordinary
end RKResearch.Certified.Graded.ShiftedWords
