module

public import RKCert.ReviewedNative.NonsingularDIRKStageFloor
public import RKCert.ReviewedNative.RowAnnihilator
public import Mathlib.LinearAlgebra.Matrix.Rank
import RKCert.ReviewedNative.Chronological.AugmentedCut
import Mathlib.Data.Nat.Find
import Mathlib.Order.Interval.Finset.Fin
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

private theorem card_le_rank_of_ordered_minor {I J : Type*} [Fintype I] [Fintype J] [LinearOrder J]
    (M : Matrix I I K) (r c : J → I)
    (upper : ∀ {i j}, i < j → M (r i) (c j) = 0)
    (pivot : ∀ i, M (r i) (c i) ≠ 0) :
    Fintype.card J ≤ M.rank := by
  let B := M.submatrix r c
  have lower : B.IsLowerTriangular := fun {_ _} hij => upper hij
  have det : B.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular B lower, Finset.prod_ne_zero_iff]
    exact fun i _ => pivot i
  rw [← Matrix.rank_of_det_ne_zero det]
  exact Matrix.rank_submatrix_le M r c

private theorem square_diagonal (M : Matrix (Fin s) (Fin s) K)
    (lower : M.IsLowerTriangular) (i : Fin s) :
    (M * M) i i = M i i * M i i :=
  lowerTriangular_mulVec_pivot lower i (fun j => M j i) (fun _ h => lower h)

private theorem volterra_live_diagonal (ha : A.IsLowerTriangular) {i : Fin s}
    (live : A i i ≠ 0) : volterraMat A i i ≠ 0 :=
  (volterraMatrix_diagonal ha (nodes A) i).trans_ne (neg_ne_zero.mpr (pow_ne_zero 2 live))

private theorem live_le_square_block (ha : A.IsLowerTriangular)
    (p : Fin s → Prop) [DecidablePred p] :
    Nat.card {i : Fin s // A i i ≠ 0 ∧ p i} ≤ ((volterraMat A * volterraMat A).toBlock p p).rank := by
  classical
  let M := volterraMat A
  let e (i : {i : Fin s // A i i ≠ 0 ∧ p i}) : {i // p i} := ⟨i.val, i.property.2⟩
  have low : M.IsLowerTriangular := lowerTriangular_volterraMatrix ha (nodes A)
  rw [Nat.card_eq_fintype_card]
  refine card_le_rank_of_ordered_minor ((M * M).toBlock p p) e e ?_ ?_
  · intro i j hij
    exact (low.mul low) (show i.val < j.val from hij)
  · intro i
    have ne := volterra_live_diagonal ha i.property.1
    change (M * M) i.val i.val ≠ 0
    rw [square_diagonal M low]
    exact mul_ne_zero ne ne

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

private theorem rank_add_shifted_pivots (M : Matrix (Fin s) (Fin s) K)
    (lower : M.IsLowerTriangular) (D U : Finset (Fin s)) {a b d : ℕ} (room : b ≤ s)
    (dis : Disjoint D U) (live : ∀ i ∈ D, M i i ≠ 0)
    (inside : ∀ i ∈ U, a ≤ i.val ∧ i.val+d < b)
    (band : ∀ i j : Fin s, a ≤ j.val → j.val ≤ i.val → i.val < b → i.val < j.val+d → M i j = 0)
    (tap : ∀ i ∈ U, ∀ j : Fin s, j.val = i.val+d → M j i ≠ 0)
    (side : Fin s → Prop) [DecidablePred side]
    (keep : ∀ i ∈ U, ∀ j : Fin s, j.val = i.val+d → side i → side j) :
    (D.filter side).card + (U.filter side).card ≤ (M.toBlock side side).rank := by
  classical
  let T := (D ∪ U).filter side
  let c (i : T) : {j : Fin s // side j} := ⟨i.val, (Finset.mem_filter.mp i.property).2⟩
  let shift (i : Fin s) (hi : i ∈ U) : Fin s := ⟨i.val+d, (inside i hi).2.trans_le room⟩
  let r (i : T) : {j : Fin s // side j} :=
    if hi : i.val ∈ U then ⟨shift i.val hi, keep i.val hi _ rfl (c i).property⟩ else c i
  have count : T.card = (D.filter side).card + (U.filter side).card := by
    have dis' : Disjoint (D.filter side) (U.filter side) := Finset.disjoint_filter_filter dis
    dsimp only [T]
    rw [Finset.filter_union, Finset.card_union_of_disjoint dis']
  rw [← count, ← Fintype.card_coe T]
  refine card_le_rank_of_ordered_minor (M.toBlock side side) r c ?_ ?_
  · intro i j hij
    have h : i.val.val < j.val.val := hij
    by_cases hi : i.val ∈ U
    · change M (r i).val j.val = 0
      rw [show (r i).val = shift i.val hi by simp [r, hi]]
      by_cases before : shift i.val hi < j.val
      · exact lower before
      · have near : j.val.val ≤ (shift i.val hi).val := le_of_not_gt before
        have close : (shift i.val hi).val < j.val.val+d := Nat.add_lt_add_right h d
        exact band _ _ ((inside _ hi).1.trans h.le) near (inside _ hi).2 close
    · change M (r i).val j.val = 0
      rw [show (r i).val = i.val by simp [r, c, hi]]
      exact lower (show i.val < j.val from hij)
  · intro i
    change M (r i).val i.val ≠ 0
    by_cases hi : i.val ∈ U
    · rw [show (r i).val = shift i.val hi by simp [r, hi]]
      exact tap i.val hi _ rfl
    · rw [show (r i).val = i.val by simp [r, c, hi]]
      exact live i.val ((Finset.mem_union.mp (Finset.mem_filter.mp i.property).1).resolve_right hi)

private theorem square_term_outside (M : Matrix (Fin s) (Fin s) K)
    (lower : M.IsLowerTriangular) {i j k : Fin s} (iz : M i i = 0) (jz : M j j = 0)
    (out : ¬ (j < k ∧ k < i)) : M i k * M k j = 0 := by
  by_cases kj : k ≤ j
  · rcases lt_or_eq_of_le kj with lt | rfl
    · rw [lower lt, mul_zero]
    · rw [jz, mul_zero]
  · have ik : i ≤ k := le_of_not_gt (fun h => out ⟨lt_of_not_ge kj, h⟩)
    rcases lt_or_eq_of_le ik with lt | rfl
    · rw [lower lt, zero_mul]
    · rw [iz, zero_mul]

/-- A consecutive run with zero diagonal and nonzero physical Volterra links
pays both kernel budgets. No order or output assumptions are needed. -/
theorem volterra_linked_run_budgets
    (ha : A.IsLowerTriangular) {a L : ℕ} (room : a+L ≤ s)
    (zeros : ∀ i : Fin s, a ≤ i.val → i.val < a+L → A i i = 0)
    (links : ∀ i j : Fin s, a ≤ i.val → j.val = i.val+1 → j.val < a+L →
      volterra A (coordinate i) j ≠ 0) :
    (∀ t ≤ s, s ≤ ((zeroDiagonalSites A Finset.univ).card - (L-4)) + volterraCutSquareRank A t) ∧
    finrank K (volterra A).ker ≤ (zeroDiagonalSites A Finset.univ).card - (L-1) := by
  classical
  let M := volterraMat A
  let D := Finset.univ.filter (fun i : Fin s => A i i ≠ 0)
  let U (d : ℕ) (B : Finset ℕ) : Finset (Fin s) :=
    ((Finset.Ico a (a+L-d)) \ B).attachFin fun j hj =>
      ((Finset.mem_Ico.mp (Finset.mem_sdiff.mp hj).1).2).trans_le ((Nat.sub_le (a+L) d).trans room)
  have chosen (d B) (i : Fin s) (hi : i ∈ U d B) :
      (a ≤ i.val ∧ i.val+d < a+L) ∧ i.val ∉ B := by
    have h := Finset.mem_sdiff.mp ((Finset.mem_attachFin _).mp hi)
    exact ⟨⟨(Finset.mem_Ico.mp h.1).1, by have := (Finset.mem_Ico.mp h.1).2; omega⟩, h.2⟩
  have card (d B) : L-d-B.card ≤ (U d B).card := by
    have c := Finset.le_card_sdiff B (Finset.Ico a (a+L-d))
    rw [Nat.card_Ico] at c
    simp only [U, Finset.card_attachFin]
    omega
  have dis (d B) : Disjoint D (U d B) := Finset.disjoint_left.mpr fun i hi hu =>
    (Finset.mem_filter.mp hi).2 (zeros i (chosen d B i hu).1.1 (by have := (chosen d B i hu).1.2; omega))
  have tri : M.IsLowerTriangular := lowerTriangular_volterraMatrix ha (nodes A)
  have zdiag (i : Fin s) (lo : a ≤ i.val) (hi : i.val < a+L) : M i i = 0 := by
    simp only [M, volterraMat, volterraMatrix_diagonal ha, zeros i lo hi, zero_pow (by decide : 2 ≠ 0), neg_zero]
  have one (i j : Fin s) (lo : a ≤ i.val) (adj : j.val = i.val+1) (hi : j.val < a+L) :
      M j i ≠ 0 := by
    have h := links i j lo adj hi
    rw [volterra_apply_eq_mulVec] at h
    change row (M j) (coordinate i) ≠ 0 at h
    rwa [row_coordinate] at h
  have band1 (i j : Fin s) (lo : a ≤ j.val) (ji : j.val ≤ i.val) (hi : i.val < a+L)
      (near : i.val < j.val+1) : M i j = 0 := by
    rw [show j = i from Fin.ext (by omega)]
    exact zdiag i (lo.trans ji) hi
  have off (i j : Fin s) (lo : a ≤ j.val) (ji : j.val ≤ i.val) (hi : i.val < a+L)
      (k : Fin s) (outside : ¬ (j < k ∧ k < i)) : M i k * M k j = 0 :=
    square_term_outside M tri (zdiag i (lo.trans ji) hi) (zdiag j lo (ji.trans_lt hi)) outside
  have band2 (i j : Fin s) (lo : a ≤ j.val) (ji : j.val ≤ i.val) (hi : i.val < a+L)
      (near : i.val < j.val+2) : (M*M) i j = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => off i j lo ji hi k ?_
    rintro ⟨left, right⟩
    have l : j.val < k.val := left
    have r : k.val < i.val := right
    omega
  have two (i j : Fin s) (lo : a ≤ i.val) (adj : j.val = i.val+2) (hi : j.val < a+L) :
      (M*M) j i ≠ 0 := by
    let k : Fin s := ⟨i.val+1, by have := j.isLt; omega⟩
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · exact mul_ne_zero (one k j (by change a ≤ i.val+1; omega) (by change j.val = i.val+1+1; omega) hi)
        (one i k lo rfl (by change i.val+1 < a+L; omega))
    · intro k' _ ne
      apply off j i lo (by omega) hi k'
      rintro ⟨left, right⟩
      apply ne
      apply Fin.ext
      change k'.val = i.val+1
      have l : i.val < k'.val := left
      have r : k'.val < j.val := right
      omega
    · simp
  have all := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun i : Fin s => A i i = 0)
  rw [Finset.card_univ, Fintype.card_fin] at all
  change (zeroDiagonalSites A Finset.univ).card + D.card = s at all
  have live (i) (mi : i ∈ D) : M i i ≠ 0 := volterra_live_diagonal ha (Finset.mem_filter.mp mi).2
  constructor
  · intro t ht
    let B := Finset.Ico (t-2) t
    let head := beforeCut (s:=s) t
    have gate (i) (mi : i ∈ U 2 B) (j : Fin s) (adj : j.val = i.val+2) : head i ↔ head j := by
      change i.val < t ↔ j.val < t
      refine ⟨fun pre => ?_, by omega⟩
      by_contra post
      exact (chosen 2 B i mi).2 (Finset.mem_Ico.mpr ⟨by omega, pre⟩)
    have side (p : Fin s → Prop) [DecidablePred p]
        (stay : ∀ i ∈ U 2 B, ∀ j : Fin s, j.val = i.val+2 → p i → p j) :=
      rank_add_shifted_pivots (M*M) (tri.mul tri) D (U 2 B) room (dis 2 B)
        (fun i h => by rw [square_diagonal M tri]; exact mul_ne_zero (live i h) (live i h))
        (fun i h => (chosen 2 B i h).1) band2
        (fun i h j e => two i j (chosen 2 B i h).1.1 e (by rw [e]; exact (chosen 2 B i h).1.2)) p stay
    have left := side head (fun i hi j e => (gate i hi j e).mp)
    have right := side (fun i => ¬ head i) (fun i hi j e => mt (gate i hi j e).mpr)
    have d := Finset.card_filter_add_card_filter_not (s:=D) head
    have u := Finset.card_filter_add_card_filter_not (s:=U 2 B) head
    have count := card 2 B
    rw [show B.card = t-(t-2) from Nat.card_Ico (t-2) t] at count
    change s ≤ (zeroDiagonalSites A Finset.univ).card-(L-4) +
      (((M*M).toBlock head head).rank + ((M*M).toBlock (fun i => ¬ head i) (fun i => ¬ head i)).rank)
    omega
  · have cap := rank_add_shifted_pivots M tri D (U 1 ∅) room (dis 1 ∅) live
      (fun i h => (chosen 1 ∅ i h).1) band1
      (fun i h j e => one i j (chosen 1 ∅ i h).1.1 e (by rw [e]; exact (chosen 1 ∅ i h).1.2))
      (fun _ => True) (fun _ _ _ _ _ => trivial)
    simp only [Finset.filter_true] at cap
    have mono : (M.toBlock (fun _ => True) (fun _ => True)).rank ≤ M.rank :=
      Matrix.rank_submatrix_le M Subtype.val Subtype.val
    have count := card 1 ∅
    simp only [Finset.card_empty, Nat.sub_zero] at count
    have eq : volterra A = M.mulVecLin := LinearMap.ext (volterra_apply_eq_mulVec A)
    have dim := (volterra A).finrank_range_add_finrank_ker
    have rankEq : M.rank = finrank K (volterra A).range := by rw [eq, Matrix.rank]
    rw [Module.finrank_fin_fun, ← rankEq] at dim
    omega

end RKResearch.Certified.Graded
