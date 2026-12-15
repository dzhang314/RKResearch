module

public import RKCert.ReviewedNative.SDIRK8LevelMarksNonzero
public import RKCert.ReviewedNative.SDIRK8ActiveReachCover
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

/-! End-to-end active strict path for order eight and at most ten stages. -/
namespace RKResearch.Certified.Graded.SDIRKEightDepth
open RKResearch SDIRKSix
open scoped Matrix BigOperators
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K} {g : K}

namespace LevelCover
variable (D : LevelCover A b g)

include D in
/-- Seven levels are insufficient at width ten, even with arbitrary inactive observations:
all seven levels are occupied; at least two interior ones are singletons. -/
theorem eleven_of_cover (ho : HasOrder 8 A b) : 11≤s := by
  classical
  by_contra! sm
  let act := Finset.univ.filter D.active
  let part (r : ℕ) := act.filter fun i => D.level i=r
  let n (r : ℕ) := (part r).card
  have occ (r) (hr : r≤6) : 1≤n r := by
    obtain ⟨i,hi,hii⟩ := D.level_occupied ho r hr
    apply Finset.card_pos.mpr
    exact ⟨i,by simp [part,act,hi,hii]⟩
  have bound : ∑ r ∈ Finset.range 7, n r ≤ s := by
    change ∑ r ∈ Finset.range 7, (act.filter (fun i => D.level i=r)).card ≤ s
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    exact le_trans (Finset.card_le_card (Finset.filter_subset _ _))
      (le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp))
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_add] at bound
  have v0 := occ 0 (by decide); have v1 := occ 1 (by decide); have v2 := occ 2 (by decide)
  have v3 := occ 3 (by decide); have v4 := occ 4 (by decide); have v5 := occ 5 (by decide)
  have v6 := occ 6 (by decide)
  have two : ∃ r t : ℕ, 0<r ∧ r<t ∧ t<6 ∧ n r=1 ∧ n t=1 := by
    by_cases q1 : n 1=1
    · by_cases q2 : n 2=1
      · exact ⟨1,2,by decide,by decide,by decide,q1,q2⟩
      by_cases q3 : n 3=1
      · exact ⟨1,3,by decide,by decide,by decide,q1,q3⟩
      by_cases q4 : n 4=1
      · exact ⟨1,4,by decide,by decide,by decide,q1,q4⟩
      exact ⟨1,5,by decide,by decide,by decide,q1,by omega⟩
    by_cases q2 : n 2=1
    · by_cases q3 : n 3=1
      · exact ⟨2,3,by decide,by decide,by decide,q2,q3⟩
      by_cases q4 : n 4=1
      · exact ⟨2,4,by decide,by decide,by decide,q2,q4⟩
      exact ⟨2,5,by decide,by decide,by decide,q2,by omega⟩
    by_cases q3 : n 3=1
    · by_cases q4 : n 4=1
      · exact ⟨3,4,by decide,by decide,by decide,q3,q4⟩
      exact ⟨3,5,by decide,by decide,by decide,q3,by omega⟩
    exact ⟨4,5,by decide,by decide,by decide,by omega,by omega⟩
  obtain ⟨r,t,hr,hrt,ht,nr,nt⟩ := two
  have calib {a : ℕ} (ha : a≤6) (na : n a=1) (i : Fin s) (hi : D.active i)
      (he : D.level i=a) : 6*nodes A i=asix g a := by
    apply D.scalar_of_constant ho ha (nodes A i)
    intro j hj je
    have same : j=i := Finset.card_le_one_iff.mp (show (part a).card ≤ 1 from le_of_eq na)
      (by simp [part,act,hj,je]) (by simp [part,act,hi,he])
    rw [same]
  exact pair_ne_zero ho (D.L_zero ho) hr hrt ht
    (D.pair_zero hrt (by omega) (calib (by omega) nr) (calib (by omega) nt))

end LevelCover

/-- Seven actual edges in `A-gI` reach an individually nonzero output.
For a common physical diagonal this is a claim about strict edges; on a general
matrix a diagonal edge of `A-gI` need not vanish. -/
theorem actual_reaches_seven (ho : HasOrder 8 A b) (hs : s≤10) (g : K) :
    ∃ j, Reaches A b g 7 j := by
  by_contra e
  let D := coverOfNoSeven (A:=A) (b:=b) (g:=g) (fun j hj => e ⟨j,hj⟩)
  have v := D.eleven_of_cover ho
  omega

/-- Strict chronology, spelled out without the scalar residual graph. -/
def Chronological (A : Matrix (Fin s) (Fin s) K) (b : Fin s → K) : ℕ → Fin s → Prop
  | 0,j => b j ≠ 0
  | k+1,j => ∃ i, j < i ∧ A i j ≠ 0 ∧ Chronological A b k i

theorem reaches_chronological (ht : A.IsLowerTriangular) (hd : ∀ i, A i i=g) (k : ℕ)
    (j : Fin s) (hj : Reaches A b g k j) : Chronological A b k j := by
  induction k generalizing j with
  | zero => exact hj
  | succ k ih =>
    obtain ⟨i,hi,h⟩ := hj
    have ne : i≠j := by
      intro eq
      subst j
      simp [edge,hd] at hi
    have aij : A i j≠0 := by simpa [edge,ne] using hi
    have ji : j < i := by
      by_contra! le
      exact aij (ht (show i < j from lt_of_le_of_ne le ne))
    exact ⟨i,ji,aij,ih i h⟩

/-- End-to-end native order-eight width/depth theorem, over any char-zero field. -/
theorem HasOrder.seven_strict_edges {g : K} (ho : HasOrder 8 A b) (hs : s≤10)
    (ht : A.IsLowerTriangular) (hd : ∀ i, A i i=g) : ∃ j, Chronological A b 7 j := by
  obtain ⟨j,h⟩ := actual_reaches_seven ho hs g
  exact ⟨j,reaches_chronological ht hd 7 j h⟩

end RKResearch.Certified.Graded.SDIRKEightDepth
