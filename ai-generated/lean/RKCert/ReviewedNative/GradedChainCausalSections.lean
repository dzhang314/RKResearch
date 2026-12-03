module

public import RKCert.ReviewedNative.GradedCausalFourReads
public import RKCert.ReviewedNative.GradedSignedPrefixPivots
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-! A complete ordered strict chain yields the true four-row window,
not a row interpolation. Sparsity is one-sided only: all skip taps
are retained and neither input nor output weights are divided out. -/
namespace RKResearch.Certified.Graded.CausalFour
open RearRead
open scoped BigOperators
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

structure Chain (M : (I→K)→ₗ[K](I→K)) (p : Fin 10→I) where
  edge : I→I→K
  read : ∀ w i,M w i=∑ j,edge i j*w j
  prior : ∀ (i j : Fin 10),edge (p i) (p j)≠0 → (j < i)
  inj : Function.Injective p
  onto : Function.Surjective p

variable {M : (I→K)→ₗ[K](I→K)} {p : Fin 10→I}

omit [DecidableEq I] in
theorem Chain.closed (T : Chain M p) (i : Fin 10) (v : I→K) (off : Before p i v) :
    M v (p i)=0 := by
  rw [T.read]
  apply Finset.sum_eq_zero
  intro j _
  obtain ⟨j,rfl⟩:=T.onto j
  by_cases q : T.edge (p i) (p j)=0
  · rw [q,zero_mul]
  · rw [off j (T.prior i j q),mul_zero]

omit [DecidableEq I] in
private theorem cut (T : Chain M p) (i : Fin 10) (V : Finset I)
    (all : ∀ (j : Fin 10),j < i → p j∈V) (w : I→K) : M w (p i)=∑ j∈V,T.edge (p i) j*w j := by
  rw [T.read]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ missing
  obtain ⟨k,rfl⟩:=T.onto j
  by_cases q : T.edge (p i) (p k)=0
  · rw [q,zero_mul]
  · exact (missing (all k (T.prior _ _ q))).elim

def Chain.window (T : Chain M p) : Window M (p 0) (p 1) (p 2) (p 3) where
  a10:=T.edge (p 1) (p 0)
  a20:=T.edge (p 2) (p 0)
  a21:=T.edge (p 2) (p 1)
  a30:=T.edge (p 3) (p 0)
  a31:=T.edge (p 3) (p 1)
  a32:=T.edge (p 3) (p 2)
  zero w:=T.closed 0 w (fun j h=>(Fin.not_lt_zero j h).elim)
  one w:=by
    rw [cut T 1 {p 0} (fun j h=>Finset.mem_singleton.mpr (congrArg p (show j=0 by omega)))]
    exact Finset.sum_singleton ..
  two w:=by
    have left (j : Fin 10) (h : j<2) : p j∈({p 0,p 1}:Finset I):=by
      obtain q|q : j=0 ∨ j=1:=by omega
      · rw [q];simp
      · rw [q];simp
    rw [cut T 2 _ left,Finset.sum_pair (T.inj.ne (by decide : (0:Fin 10)≠1))]
  three w:=by
    have left (j : Fin 10) (h : j<3) : p j∈({p 0,p 1,p 2}:Finset I):=by
      obtain q|q|q : j=0 ∨ j=1 ∨ j=2:=by omega
      · rw [q];simp
      · rw [q];simp
      · rw [q];simp
    have e01:=T.inj.ne (by decide : (0:Fin 10)≠1)
    have e02:=T.inj.ne (by decide : (0:Fin 10)≠2)
    have e12:=T.inj.ne (by decide : (1:Fin 10)≠2)
    have notin : p 0∉({p 1,p 2}:Finset I):=by simp [e01,e02]
    rw [cut T 3 _ left,Finset.sum_insert notin,Finset.sum_pair e12,add_assoc]

end RKResearch.Certified.Graded.CausalFour
