module

public import ERKLastTwoPairFold
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # Exact two-row linear graph folds of literal explicit prefixes -/
namespace RKResearch.Certified.Graded.Reverse
open RKResearch FiniteRootedTree
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K] {n : ℕ}

/-- Restore the two literal last reads from arbitrary actual linear
functionals on the earlier physical prefix. -/
def linearTailCopy (P T v : Fin n→K) : Fin (n+2)→K :=
  Fin.snoc (Fin.snoc v (row P v)) (row T v)

/-- Exact dual output row: the weights of omitted positions are
redistributed by the corresponding actual linear readback rows. -/
def linearTailFold (P T : Fin n→K) (b : Fin (n+2)→K) : Fin n→K :=
  prefixRestrict (pairPrefixBound n) b+b (pairPenult n) • P+b (pairLast n) • T

@[simp] theorem linearTailCopy_left (P T v : Fin n→K) (i : Fin n) :
    linearTailCopy P T v (pairIn i)=v i := by
  have e : (i.castSucc.castSucc : Fin (n+2))=pairIn i := rfl
  rw [←e,linearTailCopy,Fin.snoc_castSucc,Fin.snoc_castSucc]

@[simp] theorem linearTailCopy_penult (P T v : Fin n→K) :
    linearTailCopy P T v (pairPenult n)=row P v := by
  simp only [linearTailCopy,pairPenult,Fin.snoc_castSucc,Fin.snoc_last]

@[simp] theorem linearTailCopy_last (P T v : Fin n→K) :
    linearTailCopy P T v (pairLast n)=row T v := by
  simp only [linearTailCopy,pairLast,Fin.snoc_last]

theorem linearTailCopy_restrict (P T : Fin n→K) (u : Fin (n+2)→K)
    (hp : u (pairPenult n)=row P (prefixRestrict (pairPrefixBound n) u))
    (ht : u (pairLast n)=row T (prefixRestrict (pairPrefixBound n) u)) :
    linearTailCopy P T (prefixRestrict (pairPrefixBound n) u)=u := by
  funext i
  refine Fin.lastCases ?_ (fun k=>?_) i
  · simpa only [linearTailCopy_last] using ht.symm
  · refine Fin.lastCases ?_ (fun j=>?_) k
    · simpa only [linearTailCopy_penult] using hp.symm
    · change linearTailCopy P T (prefixRestrict (pairPrefixBound n) u) (pairIn j)=u (pairIn j)
      simp only [linearTailCopy_left,prefixRestrict_apply]

theorem linearTailFold_read (P T v : Fin n→K) (b : Fin (n+2)→K) :
    row (linearTailFold P T b) v=row b (linearTailCopy P T v) := by
  have h : row (linearTailFold P T b) v =
      row (prefixRestrict (pairPrefixBound n) b) v+
        b (pairPenult n)*row P v+b (pairLast n)*row T v := by
    simp only [linearTailFold,row_apply,add_dotProduct,smul_dotProduct,smul_eq_mul]
  rw [h]
  simp only [row_apply,dotProduct,Fin.sum_univ_castSucc]
  change (∑ i : Fin n,b (pairIn i)*v i)+b (pairPenult n)*row P v+b (pairLast n)*row T v =
    (∑ i : Fin n,b (pairIn i)*linearTailCopy P T v (pairIn i))+
      b (pairPenult n)*linearTailCopy P T v (pairPenult n)+
      b (pairLast n)*linearTailCopy P T v (pairLast n)
  simp only [linearTailCopy_left,linearTailCopy_penult,linearTailCopy_last]

theorem linearTailFold_error (P T : Fin n→K) (b v : Fin (n+2)→K) :
    let u := prefixRestrict (pairPrefixBound n) v
    row b v-row (linearTailFold P T b) u =
      b (pairPenult n)*(v (pairPenult n)-row P u)+b (pairLast n)*(v (pairLast n)-row T u) := by
  let u := prefixRestrict (pairPrefixBound n) v
  change row b v-row (linearTailFold P T b) u =
    b (pairPenult n)*(v (pairPenult n)-row P u)+b (pairLast n)*(v (pairLast n)-row T u)
  rw [linearTailFold_read]
  simp only [row_apply,dotProduct,Fin.sum_univ_castSucc]
  have h (i : Fin n) : (i.castSucc.castSucc : Fin (n+2))=pairIn i := rfl
  simp only [h,linearTailCopy_left,linearTailCopy_penult,linearTailCopy_last]
  change ((∑ i : Fin n,b (pairIn i)*v (pairIn i))+b (pairPenult n)*v (pairPenult n)+
    b (pairLast n)*v (pairLast n))-
    ((∑ i : Fin n,b (pairIn i)*v (pairIn i))+b (pairPenult n)*row P u+
      b (pairLast n)*row T u)=_
  simp only [row_apply,dotProduct]
  ring

/-- On the kernel of a paid row which also vanishes on the copied
column, a live terminal coefficient reduces the full two-row output
error to just the penultimate correction. -/
theorem linearTailFold_error_one_direction (P T : Fin n→K)
    (b r v : Fin (n+2)→K) (rt : r (pairLast n)≠0)
    (rv : row r v=0) (rc : row (linearTailFold P T r) (prefixRestrict (pairPrefixBound n) v)=0) :
    let u := prefixRestrict (pairPrefixBound n) v
    let κ := b (pairPenult n)-b (pairLast n)*(r (pairPenult n)/r (pairLast n))
    row b v-row (linearTailFold P T b) u=κ*(v (pairPenult n)-row P u) := by
  let u := prefixRestrict (pairPrefixBound n) v
  let x := v (pairPenult n)-row P u
  let y := v (pairLast n)-row T u
  let q := r (pairPenult n)/r (pairLast n)
  have e := linearTailFold_error P T r v
  change row r v-row (linearTailFold P T r) u=r (pairPenult n)*x+r (pairLast n)*y at e
  rw [rv,rc,sub_self] at e
  have qr : q*r (pairLast n)=r (pairPenult n) := div_mul_cancel₀ _ rt
  have killed : r (pairLast n)*(y+q*x)=0 := by linear_combination -e+x*qr
  have eq : y+q*x=0 := (mul_eq_zero.mp killed).resolve_left rt
  have bErr := linearTailFold_error P T b v
  change row b v-row (linearTailFold P T b) u=b (pairPenult n)*x+b (pairLast n)*y at bErr
  change row b v-row (linearTailFold P T b) u=(b (pairPenult n)-b (pairLast n)*q)*x
  linear_combination bErr+b (pairLast n)*eq

/-- Actual strict prefix and fold retain all ordinary rooted-tree
conditions through any size on which the two physical readbacks are
exact. In particular there is no need for the readbacks to be literal
coordinate evaluations. -/
theorem linearTailFold_hasOrder {A : Matrix (Fin (n+2)) (Fin (n+2)) K}
    {b : Fin (n+2)→K} {p q : ℕ} (P T : Fin n→K)
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder p A b) (le : q≤p)
    (paid : ∀ t : FiniteRootedTree, (t.order : ℕ)≤q →
      linearTailCopy P T (prefixRestrict (pairPrefixBound n) (Φ t A))=Φ t A) :
    HasOrder q (prefixMatrix A (pairPrefixBound n)) (linearTailFold P T b) := by
  intro t ht
  change (t.factorial : K)*row (linearTailFold P T b) (Φ t (prefixMatrix A (pairPrefixBound n)))=1
  rw [Φ_prefix strict,linearTailFold_read,paid t ht]
  exact ho t (ht.trans le)

#print axioms linearTailFold_read
#print axioms linearTailFold_error
#print axioms linearTailFold_error_one_direction
#print axioms linearTailFold_hasOrder

end
end RKResearch.Certified.Graded.Reverse
