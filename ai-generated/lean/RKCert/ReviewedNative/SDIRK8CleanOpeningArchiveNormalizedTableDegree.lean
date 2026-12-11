module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNormalizedTableRead
public import RKCert.ReviewedNative.IntegerPolyRootReplay
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases

@[expose] public section

/-! One degree proof for all twelve entries of the literal normalized
column table, and the sharp Horner-list bound used by interpolation. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NormalizedTable
open Polynomial SmallProjectiveCubicCut IntegralWord ArchiveQ0 ArchiveQ0.FrontSlot
open ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns

variable {R : Type*} [CommRing R]

private def Bound (n : ℕ) (m : Kernels R[X]) : Prop :=
  ∀ i j, (m i j).natDegree≤n

private theorem contract_degree {n : ℕ} {m : Kernels R[X]} (h : Bound n m) :
    (ExteriorPencil.contract m).natDegree≤n := by
  unfold ExteriorPencil.contract
  exact natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le
        (natDegree_add_le_of_degree_le
          (natDegree_add_le_of_degree_le (h 0 1) (h 0 2)) (h 0 3)) (h 1 2)) (h 1 3)) (h 2 3)

private theorem wedge_slopes {a b : Vectors R[X]}
    (ha : ∀i,(a i).natDegree≤3-i.val) (hb : ∀i,(b i).natDegree≤2-i.val) :
    Bound 4 (view a b) := by
  intro i j
  by_cases e : i=j
  · subst j
    simp [view,wedge]
  · have ne : i.val≠j.val := fun h=>e (Fin.ext h)
    have h₁ : 3-i.val+(2-j.val)≤4 := by omega
    have h₂ : 3-j.val+(2-i.val)≤4 := by omega
    have p := (natDegree_mul_le_of_le (ha i) (hb j)).trans h₁
    have q := (natDegree_mul_le_of_le (ha j) (hb i)).trans h₂
    simpa only [view,wedge,max_self] using natDegree_sub_le_of_le p q

private theorem rear_a2_degree (u : R) : (a2 (C u : R[X])).natDegree≤0 := by
  have c2 : C (2:R)=(2:R[X]) := map_ofNat C 2
  have eq : (C (a2 u):R[X])=a2 (C u) := by simp [a2,c2]
  simpa only [eq] using (natDegree_C (a2 u)).le

private theorem rear_head_degree (u : R) (i : Fin 4) :
    (rearHead (X:R[X]) (C u) i).natDegree≤2-i.val := by
  fin_cases i
  · change (a0 (X:R[X]) (C u)).natDegree≤2
    unfold a0
    compute_degree!
  · change (a1 (X:R[X]) (C u)).natDegree≤1
    unfold a1
    compute_degree!
  · exact rear_a2_degree u
  · simp [rearHead]

private theorem rear_hop_degree (u : R) (i : Fin 4) :
    (rearHop (X:R[X]) (C u) i).natDegree≤3-i.val := by
  fin_cases i
  · simp [rearHop,a0]
    compute_degree!
  · simp [rearHop,a0,a1]
    compute_degree!
  · simp [rearHop,a1,a2]
    compute_degree!
  · exact rear_a2_degree u

private theorem base_hop_degree (i : Fin 4) :
    (baseHop (X:R[X]) i).natDegree≤3-i.val := by
  fin_cases i <;> simp [baseHop] <;> compute_degree!

private theorem reduced_clock_degree (v : R) (i : Fin 4) :
    (reducedClock (X:R[X]) (C v) i).natDegree≤2-i.val := by
  fin_cases i
  · simp [reducedClock]
    compute_degree!
  · simp [reducedClock]
    compute_degree!
  · change ((C v:R[X])-2).natDegree≤0
    have h : (2:R[X]).natDegree≤0 := by simp
    simpa only [max_self] using natDegree_sub_le_of_le (natDegree_C v).le h
  · simp [reducedClock]

private theorem W_degree (u : R) : Bound 4 (W (X:R[X]) (C u)) :=
  wedge_slopes (rear_hop_degree u) (rear_head_degree u)

private theorem J_degree (v : R) : Bound 4 (J (X:R[X]) (C v)) := by
  intro i j
  have h := wedge_slopes (base_hop_degree (R:=R)) (reduced_clock_degree v) i j
  have h4 : ((4:R[X])).natDegree≤0 := by compute_degree!
  exact natDegree_mul_le_of_le h4 h

private theorem basis_nil_degree : Bound 1 (wordBasis (X:R[X]) []) := by
  intro i j
  simp only [wordBasis,List.map_nil,readTerminal,basisMoment,natDegree_natCast,Nat.zero_le]

private theorem basis_hop_degree : Bound 1 (wordBasis (X:R[X]) [none]) := by
  intro i j
  simp only [wordBasis,List.map_cons,List.map_nil,affine,readTerminal,basisMoment]
  compute_degree!

private theorem basis_mark_degree : Bound 1 (wordBasis (X:R[X]) [some 0]) := by
  intro i j
  simp only [wordBasis,List.map_cons,List.map_nil,affine,readTerminal,basisMoment]
  compute_degree!

private theorem pair_push_degree {m q : Kernels R[X]}
    (hm : Bound 1 m) (hq : Bound 4 q) (i j : Fin 4) :
    (pairPush m q i j).natDegree≤6 := by
  unfold pairPush
  apply contract_degree
  intro k l
  have h : (wedge (m i) (m j) k l).natDegree≤2 := by
    simpa only [wedge,max_self] using
      natDegree_sub_le_of_le (natDegree_mul_le_of_le (hm i k) (hm j l))
        (natDegree_mul_le_of_le (hm i l) (hm j k))
  exact natDegree_mul_le_of_le h (hq k l)

private theorem exterior_value_degree {m p q : Kernels R[X]}
    (hm : Bound 1 m) (hp : Bound 4 p) (hq : Bound 4 q) :
    (exteriorValue m p q).natDegree≤10 := by
  unfold exteriorValue
  apply contract_degree
  intro i j
  exact natDegree_mul_le_of_le (hp i j) (pair_push_degree hm hq i j)

private theorem exterior_polar_degree {m t p q : Kernels R[X]}
    (hm : Bound 1 m) (ht : Bound 1 t) (hp : Bound 4 p) (hq : Bound 4 q) :
    (exteriorPolar m t p q).natDegree≤10 := by
  have hadd : Bound 1 (addKernel m t) :=
    fun i j=>natDegree_add_le_of_degree_le (hm i j) (ht i j)
  unfold exteriorPolar
  simpa only [max_self] using
    natDegree_sub_le_of_le
      (natDegree_sub_le_of_le (exterior_value_degree hadd hp hq) (exterior_value_degree hm hp hq))
      (exterior_value_degree ht hp hq)

private theorem Y_entry_degree {a b : Kernels R[X]}
    (ha : Bound 4 a) (hb : Bound 4 b) (j : Fin 3) :
    (columnEntry (Y (X:R[X]) a b) j).natDegree≤10 := by
  fin_cases j
  · change (exteriorValue (wordBasis X [none]) a b).natDegree≤10
    exact exterior_value_degree basis_hop_degree ha hb
  · change (exteriorPolar (wordBasis X []) (wordBasis X [none]) a b).natDegree≤10
    exact exterior_polar_degree basis_nil_degree basis_hop_degree ha hb
  · change (exteriorPolar (wordBasis X [some 0]) (wordBasis X [none]) a b).natDegree≤10
    exact exterior_polar_degree basis_mark_degree basis_hop_degree ha hb

private theorem column_scale (s : R) (a : Segre.Col R) (j : Fin 3) :
    columnEntry (scale s a) j=s*columnEntry a j := by
  fin_cases j <;> rfl

private theorem neg_Y_entry_degree {a b : Kernels R[X]}
    (ha : Bound 4 a) (hb : Bound 4 b) (j : Fin 3) :
    (columnEntry (scale (-(1:R[X])) (Y X a b)) j).natDegree≤10 := by
  rw [column_scale]
  have h : (-(1:R[X])).natDegree≤0 := by simp
  exact natDegree_mul_le_of_le h (Y_entry_degree ha hb j)

/-- Each literal normalized entry has degree at most ten in the
diagonal, with the two opening parameters held constant. -/
theorem normalized_entry_degree (u v : R) (i : Fin 4) (j : Fin 3) :
    (normalizedEntry (X:R[X]) (C u) (C v) i j).natDegree≤10 := by
  fin_cases i
  · change (columnEntry (Y X (J X (C u)) (J X (C v))) j).natDegree≤10
    exact Y_entry_degree (J_degree u) (J_degree v) j
  · change (columnEntry (scale (-(1:R[X])) (Y X (W X (C u)) (J X (C v)))) j).natDegree≤10
    exact neg_Y_entry_degree (W_degree u) (J_degree v) j
  · change (columnEntry (scale (-(1:R[X])) (Y X (J X (C u)) (W X (C v)))) j).natDegree≤10
    exact neg_Y_entry_degree (J_degree u) (W_degree v) j
  · change (columnEntry (Y X (W X (C u)) (W X (C v))) j).natDegree≤10
    exact Y_entry_degree (W_degree u) (W_degree v) j

/-- Eleven stored coefficients imply degree at most ten,
including when the last stored coefficient is nonzero. -/
theorem horner_degree_le_length_sub_one (a : IntegerPolyRootReplay.ZP) :
    (IntegerPolyRootReplay.eval a (X:R[X])).natDegree≤a.length-1 := by
  induction a with
  | nil=>simp [IntegerPolyRootReplay.eval]
  | cons r a ih=>
    cases a with
    | nil=>simp [IntegerPolyRootReplay.eval]
    | cons b t=>
      have ht : (IntegerPolyRootReplay.eval (b::t) (X:R[X])).natDegree≤t.length := by
        simpa only [List.length_cons,Nat.add_sub_cancel] using ih
      change ((r:R[X])+X*IntegerPolyRootReplay.eval (b::t) X).natDegree≤t.length+1
      apply natDegree_add_le_of_degree_le
      · rw [natDegree_intCast]
        exact Nat.zero_le _
      · exact (natDegree_mul_le_of_le natDegree_X_le ht).trans (Nat.add_comm 1 t.length).le

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NormalizedTable
