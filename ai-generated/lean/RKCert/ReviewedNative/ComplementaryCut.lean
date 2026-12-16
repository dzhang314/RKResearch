module

public import RKCert.ReviewedNative.NonsingularDIRKStageFloor
public import RKCert.ReviewedNative.RowAnnihilator
public import Mathlib.LinearAlgebra.Matrix.Rank
import RKCert.ReviewedNative.Chronological.AugmentedCut
import RKCert.ReviewedNative.ComplementarySchurBands
import RKCert.ReviewedNative.ComplementarySchur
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
    (lower : M.IsLowerTriangular) (D U : Finset (Fin s)) {d : ℕ} (room : ∀ i ∈ U, i.val+d < s)
    (dis : Disjoint D U) (live : ∀ i ∈ D, M i i ≠ 0)
    (band : ∀ i ∈ U, ∀ j k : Fin s, k.val = i.val+d → i < j → j ≤ k → M k j = 0)
    (tap : ∀ i ∈ U, ∀ j : Fin s, j.val = i.val+d → M j i ≠ 0)
    (side : Fin s → Prop) [DecidablePred side]
    (keep : ∀ i ∈ U, ∀ j : Fin s, j.val = i.val+d → side i → side j) :
    (D.filter side).card + (U.filter side).card ≤ (M.toBlock side side).rank := by
  classical
  let T := (D ∪ U).filter side
  let c (i : T) : {j : Fin s // side j} := ⟨i.val, (Finset.mem_filter.mp i.property).2⟩
  let shift (i : Fin s) (hi : i ∈ U) : Fin s := ⟨i.val+d, room i hi⟩
  let r (i : T) : {j : Fin s // side j} :=
    if hi : i.val ∈ U then ⟨shift i.val hi, keep i.val hi _ rfl (c i).property⟩ else c i
  have count : T.card = (D.filter side).card + (U.filter side).card := by
    have dis' : Disjoint (D.filter side) (U.filter side) := Finset.disjoint_filter_filter dis
    dsimp only [T]
    rw [Finset.filter_union, Finset.card_union_of_disjoint dis']
  rw [← count, ← Fintype.card_coe T]
  refine card_le_rank_of_ordered_minor (M.toBlock side side) r c ?_ ?_
  · intro i j hij
    by_cases hi : i.val ∈ U
    · change M (r i).val j.val = 0
      rw [show (r i).val = shift i.val hi by simp [r, hi]]
      by_cases before : shift i.val hi < j.val
      · exact lower before
      · exact band i.val hi j.val _ rfl (show i.val < j.val from hij) (le_of_not_gt before)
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

/-- Selected adjacent explicit links pay kernel pivots. A selected source
with two consecutive links also pays a square pivot, except when those
two steps cross the cut. No condition on the gaps between selections is needed. -/
theorem volterra_selected_link_budgets
    (ha : A.IsLowerTriangular) (E T : Finset (Fin s))
    (links : ∀ i ∈ E, ∃ j : Fin s, j.val = i.val+1 ∧ A i i = 0 ∧ A j j = 0 ∧
      volterra A (coordinate i) j ≠ 0)
    (triples : ∀ i ∈ T, i ∈ E ∧ ∃ j ∈ E, j.val = i.val+1) :
    (∀ t ≤ s,
      let loss := (T.filter (fun i => i.val < t ∧ t ≤ i.val+2)).card
      loss ≤ 2 ∧ s ≤ ((zeroDiagonalSites A Finset.univ).card - (T.card-loss)) + volterraCutSquareRank A t) ∧
    finrank K (volterra A).ker ≤ (zeroDiagonalSites A Finset.univ).card - E.card := by
  classical
  let M := volterraMat A
  let D := Finset.univ.filter (fun i : Fin s => A i i ≠ 0)
  have tri : M.IsLowerTriangular := lowerTriangular_volterraMatrix ha (nodes A)
  have zdiag (i : Fin s) (h : A i i = 0) : M i i = 0 := by
    simp only [M, volterraMat, volterraMatrix_diagonal ha, h, zero_pow (by decide : 2 ≠ 0), neg_zero]
  have edge (i) (mi : i ∈ E) (j : Fin s) (adj : j.val = i.val+1) :
      A i i = 0 ∧ A j j = 0 ∧ M j i ≠ 0 := by
    obtain ⟨j', hv, zi, zj, hop⟩ := links i mi
    have e : j' = j := Fin.ext (hv.trans adj.symm)
    subst j'
    refine ⟨zi, zj, ?_⟩
    rw [volterra_apply_eq_mulVec] at hop
    change row (M j) (coordinate i) ≠ 0 at hop
    rwa [row_coordinate] at hop
  have bound1 (i) (mi : i ∈ E) : i.val+1 < s := by
    obtain ⟨j, e, _, _, _⟩ := links i mi
    exact e ▸ j.isLt
  have dis : Disjoint D E := Finset.disjoint_left.mpr fun i hi mi => by
    obtain ⟨_, _, zi, _, _⟩ := links i mi
    exact (Finset.mem_filter.mp hi).2 zi
  have band1 (i) (mi : i ∈ E) (j k : Fin s) (e : k.val = i.val+1) (ij : i < j) (jk : j ≤ k) :
      M k j = 0 := by
    have l : i.val < j.val := ij
    have r : j.val ≤ k.val := jk
    rw [show j = k from Fin.ext (by omega)]
    exact zdiag k (edge i mi k e).2.1
  have bound2 (i) (mi : i ∈ T) : i.val+2 < s := by
    obtain ⟨_, j, mj, e⟩ := triples i mi
    have b := bound1 j mj
    omega
  have chain (i) (mi : i ∈ T) (k : Fin s) (e : k.val = i.val+2) :
      ∃ j : Fin s, j.val = i.val+1 ∧ M i i = 0 ∧ M j j = 0 ∧ M k k = 0 ∧ M j i ≠ 0 ∧ M k j ≠ 0 := by
    obtain ⟨ei, j, ej, jv⟩ := triples i mi
    obtain ⟨zi, zj, h⟩ := edge i ei j jv
    obtain ⟨_, zk, h'⟩ := edge j ej k (by omega)
    exact ⟨j, jv, zdiag i zi, zdiag j zj, zdiag k zk, h, h'⟩
  have band2 (i) (mi : i ∈ T) (j k : Fin s) (e : k.val = i.val+2) (ij : i < j) (jk : j ≤ k) :
      (M*M) k j = 0 := by
    obtain ⟨m, mv, _, zm, zk, _, _⟩ := chain i mi k e
    have left : i.val < j.val := ij
    have right : j.val ≤ k.val := jk
    have zj : M j j = 0 := by
      rcases (show j.val = m.val ∨ j.val = k.val by omega) with em | ek
      · rwa [show j = m from Fin.ext em]
      · rwa [show j = k from Fin.ext ek]
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun r _ => square_term_outside M tri zk zj ?_
    rintro ⟨low, high⟩
    have l : j.val < r.val := low
    have h : r.val < k.val := high
    omega
  have tap2 (i) (mi : i ∈ T) (k : Fin s) (e : k.val = i.val+2) : (M*M) k i ≠ 0 := by
    obtain ⟨j, jv, zi, _, zk, first, second⟩ := chain i mi k e
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · exact mul_ne_zero second first
    · intro r _ ne
      apply square_term_outside M tri zk zi
      rintro ⟨low, high⟩
      have l : i.val < r.val := low
      have h : r.val < k.val := high
      exact ne (Fin.ext (by omega))
    · simp
  have all := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun i : Fin s => A i i = 0)
  rw [Finset.card_univ, Fintype.card_fin] at all
  change (zeroDiagonalSites A Finset.univ).card + D.card = s at all
  have live (i) (mi : i ∈ D) : M i i ≠ 0 := volterra_live_diagonal ha (Finset.mem_filter.mp mi).2
  constructor
  · intro t _
    let crosses (i : Fin s) := i.val < t ∧ t ≤ i.val+2
    let U := T.filter fun i => ¬ crosses i
    let head := beforeCut (s:=s) t
    have picked (i) (mi : i ∈ U) : i ∈ T := (Finset.mem_filter.mp mi).1
    have gate (i) (mi : i ∈ U) (j : Fin s) (adj : j.val = i.val+2) : head i ↔ head j := by
      have h : ¬ (i.val < t ∧ t ≤ i.val+2) := (Finset.mem_filter.mp mi).2
      change i.val < t ↔ j.val < t
      omega
    have side (p : Fin s → Prop) [DecidablePred p]
        (stay : ∀ i ∈ U, ∀ j : Fin s, j.val = i.val+2 → p i → p j) :=
      rank_add_shifted_pivots (M*M) (tri.mul tri) D U (d:=2) (fun i h => bound2 i (picked i h))
        (dis.mono_right (show U ⊆ E from fun i h => (triples i (picked i h)).1))
        (fun i h => by rw [square_diagonal M tri]; exact mul_ne_zero (live i h) (live i h))
        (fun i h => band2 i (picked i h)) (fun i h => tap2 i (picked i h)) p stay
    have left := side head (fun i hi j e => (gate i hi j e).mp)
    have right := side (fun i => ¬ head i) (fun i hi j e => mt (gate i hi j e).mpr)
    have d := Finset.card_filter_add_card_filter_not (s:=D) head
    have u := Finset.card_filter_add_card_filter_not (s:=U) head
    have total := Finset.card_filter_add_card_filter_not (s:=T) crosses
    change (T.filter crosses).card + U.card = T.card at total
    have sub : ((T.filter crosses).map Fin.valEmbedding) ⊆ Finset.Ico (t-2) t := by
      intro j hj
      obtain ⟨i, mi, rfl⟩ := Finset.mem_map.mp hj
      obtain ⟨lo, hi⟩ : i.val < t ∧ t ≤ i.val+2 := (Finset.mem_filter.mp mi).2
      exact Finset.mem_Ico.mpr ⟨by change t-2 ≤ i.val; omega, lo⟩
    have atMost := Finset.card_le_card sub
    rw [Finset.card_map, Nat.card_Ico] at atMost
    refine ⟨by change (T.filter crosses).card ≤ 2; omega, ?_⟩
    change s ≤ (zeroDiagonalSites A Finset.univ).card-(T.card-(T.filter crosses).card) +
      (((M*M).toBlock head head).rank + ((M*M).toBlock (fun i => ¬ head i) (fun i => ¬ head i)).rank)
    omega
  · have cap := rank_add_shifted_pivots M tri D E (d:=1) bound1 dis live band1
      (fun i h j e => (edge i h j e).2.2) (fun _ => True) (fun _ _ _ _ _ => trivial)
    simp only [Finset.filter_true] at cap
    have mono : (M.toBlock (fun _ => True) (fun _ => True)).rank ≤ M.rank :=
      Matrix.rank_submatrix_le M Subtype.val Subtype.val
    have eq : volterra A = M.mulVecLin := LinearMap.ext (volterra_apply_eq_mulVec A)
    have dim := (volterra A).finrank_range_add_finrank_ker
    have rankEq : M.rank = finrank K (volterra A).range := by rw [eq, Matrix.rank]
    rw [Module.finrank_fin_fun, ← rankEq] at dim
    omega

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
  let U (d : ℕ) : Finset (Fin s) :=
    (Finset.Ico a (a+L-d)).attachFin fun j hj =>
      (Finset.mem_Ico.mp hj).2.trans_le ((Nat.sub_le (a+L) d).trans room)
  have mem (d) (i : Fin s) : i ∈ U d ↔ a ≤ i.val ∧ i.val+d < a+L := by
    simp only [U, Finset.mem_attachFin, Finset.mem_Ico]
    omega
  have count (d) : (U d).card = L-d := by
    simp only [U, Finset.card_attachFin, Nat.card_Ico]
    omega
  have chosen (i) (mi : i ∈ U 1) : ∃ j : Fin s, j.val = i.val+1 ∧ A i i = 0 ∧ A j j = 0 ∧
      volterra A (coordinate i) j ≠ 0 := by
    obtain ⟨lo, hi⟩ := (mem 1 i).mp mi
    let j : Fin s := ⟨i.val+1, hi.trans_le room⟩
    exact ⟨j, rfl, zeros i lo (by omega), zeros j (by change a ≤ i.val+1; omega) hi, links i j lo rfl hi⟩
  have double (i) (mi : i ∈ U 2) : i ∈ U 1 ∧ ∃ j ∈ U 1, j.val = i.val+1 := by
    obtain ⟨lo, hi⟩ := (mem 2 i).mp mi
    let j : Fin s := ⟨i.val+1, by omega⟩
    refine ⟨(mem 1 i).mpr ⟨lo, by omega⟩, j, (mem 1 j).mpr ⟨?_, ?_⟩, rfl⟩
    · change a ≤ i.val+1
      omega
    · change i.val+1+1 < a+L
      omega
  obtain ⟨square, solo⟩ := volterra_selected_link_budgets ha (U 1) (U 2) chosen double
  refine ⟨fun t ht => ?_, by simpa only [count] using solo⟩
  obtain ⟨loss, paid⟩ := square t ht
  have size := count 2
  omega


/-- A physical side keeps a two-link pivot when its selected
source and its second successor both lie on that side. The minor
uses the original filtered order, with no renumbering of the cut. -/
theorem filtered_schur_pair_rank_on_side
    {n : ℕ} (L W : Matrix (Fin n) (Fin n) K)
    (strict : ∀ i j, i≤j → L i j=0)
    (lower : W.IsLowerTriangular) (unit : ∀ i, W i i=1)
    (E U : Finset (Fin n))
    (links : ∀ i ∈ E, ∃ j : Fin n, j.val=i.val+1 ∧ L j i≠0)
    (pairs : ∀ i ∈ U, i∈E ∧ ∃ j∈E, j.val=i.val+1)
    (side : Fin n → Prop) [DecidablePred side]
    (stay : ∀ i ∈ U, ∀ j : Fin n, j.val=i.val+2 → side i → side j) :
    (U.filter side).card≤((L*W*L).toBlock side side).rank := by
  classical
  have edge (i : Fin n) (hi : i∈E) (j : Fin n) (adj : j.val=i.val+1) : L j i≠0 := by
    obtain ⟨k,eq,nz⟩ := links i hi
    exact Fin.ext (eq.trans adj.symm) ▸ nz
  obtain ⟨sqZero,sqTap⟩ := schur_weighted_square_first_two_bands L W strict lower unit
  have rank := rank_add_shifted_pivots (L*W*L)
    (fun {i j} lt => sqZero i j (by have ij : i.val<j.val := lt; omega))
    ∅ U (d := 2) ?room (Finset.disjoint_empty_left _) (by simp) ?band ?tap side stay
  · simpa only [Finset.filter_empty,Finset.card_empty,zero_add] using rank
  · intro i hi
    obtain ⟨_,j,hj,ji⟩ := pairs i hi
    obtain ⟨k,kj,_⟩ := links j hj
    have room := k.isLt
    omega
  · intro i _ j k eq lo _
    have lt : i.val<j.val := lo
    exact sqZero k j (by omega)
  · intro i hi k ki
    obtain ⟨ei,j,ej,ji⟩ := pairs i hi
    have kj : k.val=j.val+1 := by omega
    rw [sqTap k j i kj ji]
    exact mul_ne_zero (edge j ej k kj) (edge i ei j ji)

/-- In the filtered zero order, the same ordered minors charge
one shift for the Schur complement and two for its corrected
square. The inverse elimination weight is unit lower triangular.
No order conditions or link counts are inferred here. -/
theorem filtered_schur_link_nullity_budgets
    {n : ℕ} (L W : Matrix (Fin n) (Fin n) K)
    (strict : ∀ i j, i≤j → L i j=0)
    (lower : W.IsLowerTriangular) (unit : ∀ i, W i i=1)
    (E T : Finset (Fin n))
    (links : ∀ i ∈ E, ∃ j : Fin n, j.val=i.val+1 ∧ L j i≠0)
    (pairs : ∀ i ∈ T, i∈E ∧ ∃ j∈E, j.val=i.val+1) :
    finrank K L.mulVecLin.ker≤n-E.card ∧
      finrank K (L*W*L).mulVecLin.ker≤n-T.card := by
  classical
  have cap (M : Matrix (Fin n) (Fin n) K) (tri : M.IsLowerTriangular)
      (U : Finset (Fin n)) (d : ℕ) (room : ∀ i ∈ U, i.val+d<n)
      (band : ∀ i ∈ U, ∀ j k : Fin n, k.val=i.val+d → i<j → j≤k → M k j=0)
      (tap : ∀ i ∈ U, ∀ j : Fin n, j.val=i.val+d → M j i≠0) :
      finrank K M.mulVecLin.ker≤n-U.card := by
    have p := rank_add_shifted_pivots M tri ∅ U (d := d) room
      (Finset.disjoint_empty_left _) (by simp) band tap (fun _ => True) (fun _ _ _ _ _ => trivial)
    simp only [Finset.filter_empty,Finset.card_empty,zero_add,Finset.filter_true] at p
    have r : U.card≤M.rank :=
      p.trans (Matrix.rank_submatrix_le M Subtype.val Subtype.val)
    have k := M.mulVecLin.finrank_range_add_finrank_ker
    change M.rank+finrank K M.mulVecLin.ker=finrank K (Fin n → K) at k
    rw [Module.finrank_fin_fun] at k
    omega
  have edge (i : Fin n) (hi : i∈E) (j : Fin n) (adj : j.val=i.val+1) : L j i≠0 := by
    obtain ⟨k,eq,nz⟩ := links i hi
    exact Fin.ext (eq.trans adj.symm) ▸ nz
  have firstRoom (i : Fin n) (hi : i∈E) : i.val+1<n := by
    obtain ⟨j,eq,_⟩ := links i hi
    exact eq ▸ j.isLt
  constructor
  · refine cap L (fun {i j} lt => strict i j lt.le) E 1 firstRoom ?_ edge
    intro i _ j k eq lo hi
    have lt : i.val<j.val := lo
    exact strict _ _ (show k.val≤j.val by omega)
  · have p := filtered_schur_pair_rank_on_side L W strict lower unit E T links pairs
      (fun _ => True) (fun _ _ _ _ _ => trivial)
    simp only [Finset.filter_true] at p
    have r : T.card≤(L*W*L).rank :=
      p.trans (Matrix.rank_submatrix_le (L*W*L) Subtype.val Subtype.val)
    have k := (L*W*L).mulVecLin.finrank_range_add_finrank_ker
    change (L*W*L).rank+finrank K (L*W*L).mulVecLin.ker=finrank K (Fin n → K) at k
    rw [Module.finrank_fin_fun] at k
    omega

/-- Compatible Schur data for one literal block pay both retained
link budgets for the original operator. This is equally applicable
to a whole kernel or either original cut; constructing the weighted
Schur data for a concrete cut is a separate obligation. -/
theorem block_schur_link_nullity_budgets
    {U : Type*} [AddCommGroup U] [Module K U] {n : ℕ}
    (T₀ : (U × (Fin n → K)) →ₗ[K] (U × (Fin n → K))) (D : U ≃ₗ[K] U)
    (F : (Fin n → K) →ₗ[K] U) (E : U →ₗ[K] (Fin n → K))
    (B : (Fin n → K) →ₗ[K] (Fin n → K))
    (blocks : ∀ u v, T₀ (u,v)=(D u+F v,E u+B v))
    (W : (Fin n → K) ≃ₗ[K] (Fin n → K)) (weight : ∀ v, W v=v+E (D.symm (D.symm (F v))))
    (L Q : Matrix (Fin n) (Fin n) K)
    (schur : L.mulVecLin=B-E.comp (D.symm.toLinearMap.comp F))
    (inverseWeight : Q.mulVecLin=W.symm.toLinearMap)
    (strict : ∀ i j, i≤j → L i j=0) (lower : Q.IsLowerTriangular) (unit : ∀ i, Q i i=1)
    (links pairs : Finset (Fin n))
    (first : ∀ i ∈ links, ∃ j : Fin n, j.val=i.val+1 ∧ L j i≠0)
    (second : ∀ i ∈ pairs, i∈links ∧ ∃ j∈links, j.val=i.val+1) :
    finrank K T₀.ker≤n-links.card ∧ finrank K (T₀.comp T₀).ker≤n-pairs.card := by
  obtain ⟨⟨e,_⟩,⟨e₂,_⟩⟩ := block_schur_kernel_projection_equivs T₀ D F E B blocks W weight
  have d₁ := e.finrank_eq
  have d₂ := e₂.finrank_eq
  have mul : (L*Q*L).mulVecLin=L.mulVecLin.comp (Q.mulVecLin.comp L.mulVecLin) := by
    rw [Matrix.mulVecLin_mul,Matrix.mulVecLin_mul,LinearMap.comp_assoc]
  rw [← schur] at d₁
  rw [← schur,← inverseWeight,← mul] at d₂
  obtain ⟨l,r⟩ := filtered_schur_link_nullity_budgets L Q strict lower unit links pairs first second
  exact ⟨d₁.trans_le l,d₂.trans_le r⟩


end RKResearch.Certified.Graded
