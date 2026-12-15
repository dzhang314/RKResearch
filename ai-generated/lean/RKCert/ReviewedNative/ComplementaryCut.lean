module

public import RKCert.ReviewedNative.NonsingularDIRKStageFloor
public import RKCert.ReviewedNative.RowAnnihilator
public import Mathlib.LinearAlgebra.Matrix.Rank
import RKCert.ReviewedNative.Chronological.AugmentedCut
import Mathlib.Data.Nat.Find
import Lean.Elab.Tactic.Omega

public section

/-! # A single cut counts complementary kernel losses

Enlarge each supported side by the corresponding Volterra image.
The two principal square ranks pay for the enlargement. The nonzero
diagonals on each side already pay the old zero-site budget. -/

namespace RKResearch.Certified.Graded

open Module Reverse Chronological
open scoped Matrix

variable {K : Type*} [Field K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K}
    {X Y : Submodule K (Fin s → K)}

private theorem cut_side_budget {D E T : Submodule K (Fin s → K)}
    (inside : D ≤ T) (orthogonal : D ≤ annih E) :
    finrank K D + finrank K (E ⊔ annih T : Submodule K (Fin s → K)) ≤ s := by
  have dis : E ⊔ annih T ≤ annih D := by
    apply sup_le _ (annih_antitone inside)
    rw [← annih_annih E]
    exact annih_antitone orthogonal
  have cap := finrank_annih D
  rw [Fintype.card_fin] at cap
  have := Submodule.finrank_mono dis
  omega

/-- Enlarge each supported half of the cut by its local image. Its overlap
with the original kernel loses at most the local nullity of this image. -/
theorem complementary_cut_rank_add_square_images
    (L Lstar : (Fin s → K) →ₗ[K] (Fin s → K))
    (adj : ∀ y x, row (Lstar y) x = row y (L x))
    (S : Submodule K (Fin s → K))
    (stable : S.map L ≤ S)
    (xker : X ≤ L.ker) (yker : Y ≤ Lstar.ker)
    (rear : X ⊓ S ≤ annih Y)
    (front : Y ⊓ annih S ≤ annih X) :
    finrank K X + finrank K Y + finrank K ((S.map L).map L) +
      finrank K (((annih S).map Lstar).map Lstar) ≤ s := by
  let P := annih S
  let R := S.map L
  let Q := P.map Lstar
  have qP : Q ≤ P := by
    rintro _ ⟨y, hy, rfl⟩
    apply mem_annih.mpr
    intro x hx
    rw [adj]
    exact mem_annih.mp hy _ (stable (Submodule.mem_map_of_mem hx))
  have rY : R ≤ annih Y := by
    rintro _ ⟨x, _, rfl⟩
    apply mem_annih.mpr
    intro y hy
    rw [row_apply, dotProduct_comm, ← row_apply, ← adj,
      LinearMap.mem_ker.mp (yker hy), row_apply, zero_dotProduct]
  have qX : Q ≤ annih X := by
    rintro _ ⟨y, _, rfl⟩
    apply mem_annih.mpr
    intro x hx
    rw [adj, LinearMap.mem_ker.mp (xker hx), map_zero]
  have gain (T : (Fin s → K) →ₗ[K] (Fin s → K))
      (U W : Submodule K (Fin s → K)) (ker : U ⊓ W ≤ T.ker) :
      finrank K U + finrank K (W.map T) ≤ finrank K (U ⊔ W : Submodule K (Fin s → K)) := by
    have sup := Submodule.finrank_sup_add_finrank_inf_eq U W
    have dim := finrank_map_add_localKer T W
    have inf := Submodule.finrank_mono
      (show U ⊓ W ≤ W ⊓ T.ker from le_inf inf_le_right ker)
    omega
  have a := cut_side_budget (D:=(X ⊓ S) ⊔ R) (E:=Y) (T:=S)
    (sup_le inf_le_right stable) (sup_le rear rY)
  have b := cut_side_budget (D:=(Y ⊓ P) ⊔ Q) (E:=X) (T:=annih S)
    (sup_le inf_le_right qP) (sup_le front qX)
  change _ + finrank K (Y ⊔ P : Submodule K (Fin s → K)) ≤ s at a
  rw [annih_annih] at b
  have fr := gain L (X ⊓ S) R (inf_le_left.trans (inf_le_left.trans xker))
  have rr := gain Lstar (Y ⊓ P) Q (inf_le_left.trans (inf_le_left.trans yker))
  have sep : finrank K S + finrank K P = s := by
    simpa only [Fintype.card_fin] using finrank_annih S
  have ux := Submodule.finrank_sup_add_finrank_inf_eq X S
  have uy := Submodule.finrank_sup_add_finrank_inf_eq Y P
  change finrank K X + finrank K Y + finrank K (R.map L) + finrank K (Q.map Lstar) ≤ s
  omega

private theorem annih_cutRows_ker (p : Fin s → Prop) :
    annih (cutRows K p).ker = (cutRows K (fun i => ¬ p i)).ker := by
  classical
  ext y
  constructor
  · intro hy
    apply LinearMap.mem_ker.mpr
    funext i
    change y i.val = 0
    rw [← row_coordinate y i.val]
    apply mem_annih.mp hy
    apply LinearMap.mem_ker.mpr
    funext j
    have ne : j.val ≠ i.val := fun e => i.property (e ▸ j.property)
    change coordinate (K:=K) i.val j.val = 0
    simp [coordinate, ne]
  · intro hy
    refine mem_annih.mpr fun x hx => ?_
    rw [row_apply, dotProduct]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h : p i
    · rw [show x i = 0 from congrFun (LinearMap.mem_ker.mp hx) ⟨i, h⟩, mul_zero]
    · rw [show y i = 0 from congrFun (LinearMap.mem_ker.mp hy) ⟨i, h⟩, zero_mul]

private theorem square_block_rank_le (M : Matrix (Fin s) (Fin s) K)
    (p q : Fin s → Prop) [DecidablePred p] [DecidablePred q] (dis : ∀ i, q i → ¬ p i) :
    ((M * M).toBlock q q).rank ≤ finrank K (((cutRows K p).ker.map (mat M)).map (mat M)) := by
  let e (i : {i // q i}) : {i // ¬ p i} := ⟨i.val, dis i.val i.property⟩
  calc
    _ ≤ ((M * M).toBlock q (fun i => ¬ p i)).rank :=
      Matrix.rank_submatrix_le ((M * M).toBlock q (fun i => ¬ p i)) id e
    _ = finrank K ((((cutRows K p).ker.map (mat M)).map (mat M)).map (cutRows K q)) := by
      have read := cutRows_map_ker_eq_range (M * M) p q
      rw [Matrix.mulVecLin_mul, Submodule.map_comp] at read
      exact congrArg (fun U : Submodule K ({i // q i} → K) => finrank K U) read.symm
    _ ≤ _ := Submodule.finrank_map_le _ _

private abbrev volterraMat (A : Matrix (Fin s) (Fin s) K) :=
  Matrix.diagonal (nodes A) * A - A * Matrix.diagonal (nodes A) - A * A

private abbrev beforeCut (t : ℕ) (i : Fin s) : Prop := i.val < t

/-- Sum of the two principal ranks of the squared Volterra operator at an
original cut. For a lower triangular operator these blocks are the squares
of the corresponding principal blocks. -/
@[expose] noncomputable def volterraCutSquareRank (A : Matrix (Fin s) (Fin s) K) (t : ℕ) : ℕ :=
  let M := Matrix.diagonal (nodes A) * A - A * Matrix.diagonal (nodes A) - A * A
  let head (i : Fin s) := i.val < t
  ((M * M).toBlock head head).rank + ((M * M).toBlock (fun i => ¬ head i) (fun i => ¬ head i)).rank

private theorem volterra_square_at (ha : A.IsLowerTriangular)
    (right : X ≤ (volterra A).ker) (left : Y ≤ annih (volterra A).range) (t : ℕ)
    (rear : ∀ x ∈ X, (∀ i : Fin s, i.val < t → x i = 0) → x ∈ annih Y)
    (front : ∀ y ∈ Y, (∀ i : Fin s, t ≤ i.val → y i = 0) → y ∈ annih X) :
    finrank K X + finrank K Y + volterraCutSquareRank A t ≤ s := by
  let M := volterraMat A
  let S : Submodule K (Fin s → K) := (cutRows K (beforeCut t)).ker
  have eq : volterra A = mat M := LinearMap.ext (volterra_apply_eq_mulVec A)
  rw [eq] at right left
  have stable : S.map (mat M) ≤ S := by
    rintro _ ⟨x, hx, rfl⟩
    apply LinearMap.mem_ker.mpr
    funext i
    change (M *ᵥ x) i.val = 0
    have zeroAt (j : Fin s) (hj : j.val < t) : x j = 0 :=
      congrFun (LinearMap.mem_ker.mp hx) ⟨j, hj⟩
    rw [lowerTriangular_mulVec_pivot (lowerTriangular_volterraMatrix ha (nodes A)) i.val x
      (fun j hj => zeroAt j ((show j.val < i.val from hj).trans i.property)),
      zeroAt i.val i.property, mul_zero]
  have adj := row_mat_transpose M
  have yker : Y ≤ (mat M.transpose).ker := by
    intro y hy
    exact LinearMap.mem_ker.mpr (funext fun i =>
      (row_coordinate (mat M.transpose y) i).symm.trans
        ((adj y (coordinate i)).trans (mem_annih.mp (left hy) _ (LinearMap.mem_range_self _ _))))
  have hr : X ⊓ S ≤ annih Y := fun _ hx =>
    rear _ hx.1 (fun i hi => congrFun (LinearMap.mem_ker.mp hx.2) ⟨i, hi⟩)
  have hp : annih S = (cutRows K (fun i => ¬ beforeCut t i)).ker := annih_cutRows_ker _
  have hf : Y ⊓ annih S ≤ annih X := by
    rw [hp]
    exact fun _ hy => front _ hy.1 (fun i hi =>
      congrFun (LinearMap.mem_ker.mp hy.2) ⟨i, not_lt_of_ge hi⟩)
  have h := complementary_cut_rank_add_square_images (mat M) (mat M.transpose) adj S
    stable right yker hr hf
  rw [hp] at h
  have a := square_block_rank_le M (beforeCut t) (fun i => ¬ beforeCut t i) (fun _ h => h)
  change _ ≤ finrank K ((S.map (mat M)).map (mat M)) at a
  have b := square_block_rank_le M.transpose (fun i => ¬ beforeCut t i) (beforeCut t)
    (fun _ h n => n h)
  rw [← Matrix.transpose_mul M M] at b
  rw [show (((M * M).transpose).toBlock (beforeCut t) (beforeCut t)).rank =
      ((M * M).toBlock (beforeCut t) (beforeCut t)).rank from Matrix.rank_transpose _] at b
  change finrank K X + finrank K Y +
    (((M * M).toBlock (beforeCut t) (beforeCut t)).rank +
      ((M * M).toBlock (fun i => ¬ beforeCut t i) (fun i => ¬ beforeCut t i)).rank) ≤ s
  omega

private theorem live_le_square_block (ha : A.IsLowerTriangular)
    (p : Fin s → Prop) [DecidablePred p] :
    Nat.card {i : Fin s // A i i ≠ 0 ∧ p i} ≤ ((volterraMat A * volterraMat A).toBlock p p).rank := by
  classical
  let M := volterraMat A
  let e (i : {i : Fin s // A i i ≠ 0 ∧ p i}) : {i // p i} := ⟨i.val, i.property.2⟩
  let B := ((M * M).toBlock p p).submatrix e e
  have low : M.IsLowerTriangular := lowerTriangular_volterraMatrix ha (nodes A)
  have tri : B.IsLowerTriangular := fun {i j} h => (low.mul low) (show i.val < j.val from h)
  have det : B.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular B tri]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    have ne : M i.val i.val ≠ 0 := (volterraMatrix_diagonal ha (nodes A) i.val).trans_ne
      (neg_ne_zero.mpr (pow_ne_zero 2 i.property.1))
    change (M * M) i.val i.val ≠ 0
    rw [show (M * M) i.val i.val = M i.val i.val * M i.val i.val from
      lowerTriangular_mulVec_pivot low i.val (fun j => M j i.val) (fun _ h => low h)]
    exact mul_ne_zero ne ne
  rw [Nat.card_eq_fintype_card, ← Matrix.rank_of_det_ne_zero det]
  exact Matrix.rank_submatrix_le _ e e

/-- Both kernel losses fit in the original width after adjoining the two
principal square ranks at one cut. Neither vector needs to be separated
from the whole opposite space if it already annihilates that space. -/
theorem volterra_complementary_square_cut (ha : A.IsLowerTriangular)
    (right : X ≤ (volterra A).ker) (left : Y ≤ annih (volterra A).range)
    (cut : ∀ i : Fin s, ∀ x ∈ X, ∀ y ∈ Y,
      (∀ j, j < i → x j = 0) → (∀ j, i < j → y j = 0) →
      x ∈ annih Y ∨ y ∈ annih X) :
    ∃ t ≤ s, finrank K X + finrank K Y + volterraCutSquareRank A t ≤ s := by
  classical
  let P (t : ℕ) := t = s ∨ ∃ y ∈ Y, (∀ j : Fin s, t < j.val → y j = 0) ∧ y ∉ annih X
  have ex : ∃ t, P t := ⟨s, Or.inl rfl⟩
  let t := Nat.find ex
  have le : t ≤ s := Nat.find_min' ex (Or.inl rfl)
  refine ⟨t, le, volterra_square_at ha right left t ?_ ?_⟩
  · intro x hx start
    by_cases ht : t = s
    · have eq : x = 0 := funext fun j => start j (by omega)
      rw [eq]
      exact (annih Y).zero_mem
    have hit : P t := Nat.find_spec ex
    obtain ⟨y, hy, stop, live⟩ := hit.resolve_left ht
    exact (cut ⟨t, by omega⟩ x hx y hy start stop).resolve_right live
  · intro y hy stop
    by_cases ht : t = 0
    · have eq : y = 0 := funext fun j => stop j (by omega)
      rw [eq]
      exact (annih X).zero_mem
    by_contra live
    exact Nat.find_min ex (show t-1 < t by omega)
      (Or.inr ⟨y, hy, fun j hj => stop j (by omega), live⟩)

/-- It suffices to separate the two supports only when neither vector
already annihilates the whole opposite space. Pure defects may survive. -/
theorem volterra_complementary_cut (ha : A.IsLowerTriangular)
    (right : X ≤ (volterra A).ker) (left : Y ≤ annih (volterra A).range)
    (cut : ∀ i : Fin s, ∀ x ∈ X, ∀ y ∈ Y,
      (∀ j, j < i → x j = 0) → (∀ j, i < j → y j = 0) →
      x ∈ annih Y ∨ y ∈ annih X) :
    finrank K X + finrank K Y ≤ (zeroDiagonalSites A Finset.univ).card := by
  classical
  obtain ⟨t, _, h⟩ := volterra_complementary_square_cut ha right left cut
  let head : Fin s → Prop := beforeCut t
  let M := volterraMat A * volterraMat A
  let live := Finset.univ.filter (fun i => A i i ≠ 0)
  have liveCap (p : Fin s → Prop) [DecidablePred p] :
      (live.filter p).card ≤ (M.toBlock p p).rank := by
    have cap := live_le_square_block ha p
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at cap
    simpa only [live, Finset.filter_filter] using cap
  have a := liveCap head
  have b := liveCap (fun i => ¬ head i)
  have count := Finset.card_filter_add_card_filter_not (s := live) head
  have total := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => A i i = 0)
  rw [Finset.card_univ, Fintype.card_fin] at total
  change (zeroDiagonalSites A Finset.univ).card + live.card = s at total
  change finrank K X + finrank K Y +
    ((M.toBlock head head).rank + (M.toBlock (fun i => ¬ head i) (fun i => ¬ head i)).rank) ≤ s at h
  omega

end RKResearch.Certified.Graded
