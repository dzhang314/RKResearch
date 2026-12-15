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

end RKResearch.Certified.Graded.ShiftedWords

/-! Lifting a shifted-word calculation to an arbitrary linear probe.
The probe only has to agree on normalized trees up to the budget
that is actually used. -/
namespace RKResearch.Certified.Graded.ShiftedProbes
open FiniteRootedTree ShiftedWords
open scoped FiniteRootedTree Matrix
variable {I K : Type*} [Fintype I] [Field K]

def run (A : Matrix I I K) : List (Letter K)→(I→K)→ₗ[K](I→K)
  | []=>LinearMap.id
  | op::w=>(run A w).comp (act A op)

def expand (f : ℕ→K) : List (Letter K)→ℕ→K
  | [],n=>f n
  | .hop g::w,n=>expand f w (n+1)/(n:K)-g*expand f w n
  | .mark z::w,n=>expand f w (n+1)-z*expand f w n

theorem probe_tree [CharZero K] (A : Matrix I I K) (L : (I→K)→ₗ[K]K) (f : ℕ→K) (q : ℕ)
    (h : ∀ t : FiniteRootedTree,(t.order:ℕ)≤q → L (normTree A t)=f (t.order:ℕ))
    (w : List (Letter K)) (t : FiniteRootedTree) (pay : (t.order:ℕ)+w.length≤q) :
    L (run A w (normTree A t))=expand f w (t.order:ℕ) := by
  induction w generalizing t with
  | nil=>exact h t (by simpa only [List.length_nil,Nat.add_zero] using pay)
  | cons op w ih=>
    have base:=ih t (by simp only [List.length_cons] at pay;omega)
    cases op with
    | hop g=>
      have e:=ih (.leaf ◂ t) (by
        simp only [order,PNat.add_coe,PNat.one_coe,List.length_cons] at pay ⊢
        omega)
      have nz : ((t.order:ℕ):K)≠0:=Nat.cast_ne_zero.mpr (ne_of_gt t.order.property)
      have unit : L (run A w (mat A (normTree A t)))=expand f w ((t.order:ℕ)+1)/(t.order:ℕ):=by
        apply (eq_div_iff nz).mpr
        rw [normTree_unary,map_smul,map_smul,smul_eq_mul] at e
        simpa only [order,PNat.add_coe,PNat.one_coe,Nat.add_comm 1,mul_comm] using e
      change L (run A w (mat A (normTree A t)-g • normTree A t))=_
      rw [map_sub,map_smul,map_sub,map_smul,smul_eq_mul,base,unit]
      rfl
    | mark z=>
      have e:=ih (t ◂ .leaf) (by
        simp only [order,PNat.add_coe,PNat.one_coe,List.length_cons] at pay ⊢
        omega)
      rw [normTree_clock] at e
      change L (run A w (Graded.diag (nodes A) (normTree A t)-z • normTree A t))=_
      rw [map_sub,map_smul,map_sub,map_smul,smul_eq_mul,base,e]
      simp only [expand,order,PNat.add_coe,PNat.one_coe]

theorem read_run (A : Matrix I I K) (b : I→K) (w : List (Letter K)) (x : I→K) :
    reading A b w x=b ⬝ᵥ run A w x := by
  induction w generalizing x with
  | nil=>rfl
  | cons p w ih=>exact ih (act A p x)

end RKResearch.Certified.Graded.ShiftedProbes

namespace RKResearch.Certified.Graded.ShiftedWords

open RKResearch FiniteRootedTree
open scoped Matrix
variable {I K : Type*} [Fintype I] [Field K]

private theorem expand_model (w : List (Letter K)) (n : ℕ) :
    ShiftedProbes.expand (fun n => 1 / (n : K)) w n = model w n := by
  induction w generalizing n with
  | nil => rfl
  | cons o w ih => cases o <;> simp only [ShiftedProbes.expand, model, ih]

variable [CharZero K] {A : Matrix I I K} {b : I → K} {p : ℕ}

/-- The actual ordinary order budget is one input tree plus the number
of operations, including every scalar shift. -/
theorem reading_normTree (ho : HasOrder p A b) (w : List (Letter K)) :
    ∀ t : FiniteRootedTree,(t.order:ℕ)+w.length≤p →
      reading A b w (normTree A t)=model w (t.order:ℕ) := by
  intro t paid
  rw [ShiftedProbes.read_run, ← row_apply, ← expand_model]
  refine ShiftedProbes.probe_tree A (row b) _ p ?_ w t paid
  intro u hu
  have nz : ((u.order : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt u.order.pos)
  apply (eq_div_iff nz).2
  simpa only [probe, Nat.zero_add, pow_zero, mul_one, mul_comm] using
    probe_normTree ho u 0 (by simpa only [Nat.zero_add] using hu)

theorem reading_one (ho : HasOrder p A b) (w : List (Letter K)) (paid : 1+w.length≤p) :
    reading A b w 1=model w 1 := by
  simpa only [normTree_leaf,order,PNat.one_coe] using reading_normTree ho w .leaf paid

end RKResearch.Certified.Graded.ShiftedWords
