module

public import PrefixRankIntervals
public import ReviewedEndpoint

@[expose] public section

namespace ERKPhysical.PrefixRank
open ERKEndpoint ERKEndpoint.Reviewed ERK11PrefixRank RKResearch Finset
open scoped Matrix
set_option maxRecDepth 120000
set_option maxHeartbeats 0

def pIndex (j : Nat) : Fin 17 := ⟨j%17,Nat.mod_lt _ (by decide)⟩

private theorem pIndex_self (j : Fin 17) : pIndex j.val=j :=
  Fin.ext (Nat.mod_eq_of_lt j.isLt)

private theorem coeffIndex (i j : Nat) (hi : i<17) (hj : j<17) :
    A (pIndex i) (pIndex j)=coeffRead i j := by
  simp [A,pIndex,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj,coeffRead]

private theorem sumN_range (n : Nat) (f : Nat→ℝ) :
    sumN n f=∑ j∈range n,f j := by
  induction n with
  | zero=>simp [sumN]
  | succ n ih=>rw [sumN,ih,Finset.sum_range_succ]

private theorem incoming_eq (i : Fin 17) (t : Tree) :
    incoming A i (toRK t)=(t.order:ℝ)*∑ j:Fin 17,A i j*Reviewed.norm A (toRK t) j := by
  simp only [incoming,Reviewed.norm,Matrix.mulVec_apply_eq_sum,FiniteRootedTree.factorial,
    PNat.mul_coe,Nat.cast_mul,ord,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The interval evaluator reads true normalized derivatives of the
reviewed rooted-tree data on the first eight literal physical rows. The
matrix sum is cut only by strictness, never by discarding a nonzero tap. -/
theorem numeric_eq_norm (t : Tree) (i : Nat) (hi : i<8) :
    numeric t i=Reviewed.norm A (toRK t) (pIndex i) := by
  induction t generalizing i with
  | leaf =>
    simpa only [numeric,Tree.profile] using profile_eq A (pIndex i) .leaf
  | graft t s iht ihs =>
    rw [numeric,iht i hi,←profile_eq A (pIndex i) (.graft t s)]
    rw [Tree.profile,profile_eq,incoming_eq]
    let f (j : Nat) := A (pIndex i) (pIndex j)*Reviewed.norm A (toRK s) (pIndex j)
    have hf : (∑ j:Fin 17,A (pIndex i) j*Reviewed.norm A (toRK s) j)=∑ j∈range 17,f j := by
      rw [←Fin.sum_univ_eq_sum_range f 17]
      apply Finset.sum_congr rfl
      intro j _
      simp [f,pIndex_self]
    have hcut : (∑ j∈range 17,f j)=∑ j∈range i,f j := by
      symm
      apply Finset.sum_subset (range_mono (by omega))
      intro j hj hji
      have h17 := Finset.mem_range.mp hj
      have hji' : ¬ (j < i) := by simpa [Finset.mem_range] using hji
      rw [show f j=coeffRead i j*Reviewed.norm A (toRK s) (pIndex j) by
        simp only [f]; rw [coeffIndex i j (by omega) h17]]
      simp [coeffRead,af,hji',zero_V]
    rw [hf,hcut,sumN_range]
    have hs : (∑ j∈range i,coeffRead i j*numeric s j)=∑ j∈range i,f j := by
      apply Finset.sum_congr rfl
      intro j hj
      have hji := Finset.mem_range.mp hj
      rw [ihs j (by omega)]
      simp only [f]
      rw [coeffIndex i j (by omega) (by omega)]
    rw [hs]

private theorem sampleOrder (i : Nat) (hi : i<8) :
    (samples[i]!).order≤5 := by
  have h : i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6∨i=7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- All reviewed elementary derivatives through size five separate
covectors supported on the first eight physical stages of the literal
real tableau. This is the actual rank used before choosing donor rows. -/
theorem literalPrefixSeparates (z : Nat→ℝ)
    (hz : ∀ t : FiniteRootedTree, (t.order:ℕ)≤5 →
      ∑ j∈range 8,z j*Φ t A (pIndex j)=0) :
    ∀ j<8,z j=0 := by
  apply literalNumericSampleKernel
  intro i hi
  rw [sumN_range]
  let t := toRK (samples[i]!)
  have ht : (t.order:ℕ)≤5 := by simpa only [t,ord] using sampleOrder i hi
  have hz' := hz t ht
  calc
    (∑ j∈range 8,sampleReal i j*z j)=
        ((t.forestFactorial:ℕ):ℝ)*∑ j∈range 8,z j*Φ t A (pIndex j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [sampleReal,numeric_eq_norm _ j (Finset.mem_range.mp hj)]
      change (((t.forestFactorial:ℕ):ℝ)*Φ t A (pIndex j))*z j=_
      ring
    _=0 := by rw [hz',mul_zero]

#print axioms numeric_eq_norm
#print axioms literalPrefixSeparates

end ERKPhysical.PrefixRank
