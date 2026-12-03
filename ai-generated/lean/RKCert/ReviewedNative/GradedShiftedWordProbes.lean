module

public import RKCert.ReviewedNative.GradedShiftedWordMoments

@[expose] public section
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

end RKResearch.Certified.Graded.ShiftedProbes
