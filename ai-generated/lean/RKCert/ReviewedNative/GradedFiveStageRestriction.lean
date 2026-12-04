module

public import RKCert.ReviewedNative.GradedChainCausalSections
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! Restrict a strict chronological chain to its first five sites and normalize
there only. Later site weights need not be nonzero. This transports physical
matrix words into the genuinely reconstructed five-stage prefix. -/
namespace RKResearch.Certified.Graded.CausalFour
open scoped Matrix
variable {I K : Type*} [Fintype I] [Field K] {p : Fin 10→I} {M : (I→K)→ₗ[K](I→K)}

abbrev firstFive (p : Fin 10→I) (i : Fin 5) : I:=p (Fin.castAdd 5 i)

def sampleFive (p : Fin 10→I) (z : I→K) : (I→K)→ₗ[K](Fin 5→K) where
  toFun w i:=w (firstFive p i)/z (firstFive p i)
  map_add' u v:=by funext i;exact add_div _ _ _
  map_smul' t v:=by funext i;change (t*v _)/z _=t*(v _/z _);ring

def Chain.prefixMatrix (T : Chain M p) (z : I→K) : Matrix (Fin 5) (Fin 5) K :=
  Matrix.of (fun i j=>T.edge (firstFive p i) (firstFive p j)*z (firstFive p j)/z (firstFive p i))

theorem Chain.firstFive_sum (T : Chain M p) (w : I→K) (i : Fin 5) :
    M w (firstFive p i)=∑ j : Fin 5,T.edge (firstFive p i) (firstFive p j)*w (firstFive p j):=by
  classical
  let F:Fin 10→K:=fun k=>T.edge (firstFive p i) (p k)*w (p k)
  have all : ∑ j,T.edge (firstFive p i) j*w j=∑k,F k:=
    (Fintype.sum_equiv (Equiv.ofBijective p ⟨T.inj,T.onto⟩) _ _ (fun _=>rfl)).symm
  have dead (k : Fin 5) : F (Fin.natAdd 5 k)=0:=by
    have no : T.edge (firstFive p i) (p (Fin.natAdd 5 k))=0:=by
      by_contra nz
      have earlier:=T.prior (Fin.castAdd 5 i) (Fin.natAdd 5 k) nz
      have q : (5 : ℕ) + k.val < i.val:=earlier
      have :=i.isLt
      omega
    exact mul_eq_zero.mpr (Or.inl no)
  rw [T.read,all,Fin.sum_univ_add (a:=5) (b:=5) F]
  simp only [dead,Finset.sum_const_zero,add_zero]
  rfl

theorem Chain.normalized_step (T : Chain M p) (z : I→K) (live : ∀j,z (firstFive p j)≠0) (w : I→K) :
    sampleFive p z (M w)=T.prefixMatrix z *ᵥ sampleFive p z w:=by
  funext i
  change M w (firstFive p i)/z (firstFive p i)=∑ j,
    (T.edge (firstFive p i) (firstFive p j)*z (firstFive p j)/z (firstFive p i))*
      (w (firstFive p j)/z (firstFive p j))
  rw [T.firstFive_sum,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  field_simp [live i,live j]

omit [Fintype I] in
theorem normalized_clock (z c w : I→K) :
    sampleFive p z (c*w)=(fun i=>c (firstFive p i))*sampleFive p z w:=by
  funext i
  exact mul_div_assoc _ _ _

omit [Fintype I] in
theorem normalized_seed (z : I→K) (live : ∀j,z (firstFive p j)≠0) : sampleFive p z z=1:=by
  funext i
  exact div_self (live i)

end RKResearch.Certified.Graded.CausalFour
