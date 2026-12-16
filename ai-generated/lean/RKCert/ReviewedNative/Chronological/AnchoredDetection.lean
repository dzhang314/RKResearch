module

public import RKCert.ReviewedNative.Chronological.AnchoredSaturation
import Lean.Elab.Tactic.Omega

public section

/-! # Reading the errors from the start of a weak plateau -/

namespace RKResearch.Certified.Graded.Chronological

open Module Reverse

variable {K : Type*} [Field K] {n g d : ℕ}

local notation "E" => Fin n → K

/-- At every later prefix the primitive rows have rank at least the
ingress on the errors annihilated by Z. They already have that rank
at the starting cut, not just at the end of the plateau. -/
theorem AnchoredRows.plateau_read {x : E} {T B : E →ₗ[K] E} {R C Z : Submodule K E}
    (h : AnchoredRows g 0 x T B R C (C ⊓ Z)) (rz : R ≤ Z) (mark : rowPrefix K n 1 ≤ Z)
    {a c : ℕ} (start : 0 < a) (ac : a ≤ c) (endCut : c ≤ n)
    (flat : rowLevel T (C ⊓ Z) 0 a = rowLevel T (C ⊓ Z) 0 c)
    {i : ℕ} (ai : a ≤ i) (bound : i ≤ n) :
    let u := rowIngress T 0 a c
    let A := (rowPrefix K n i ⊓ R).map B
    u + finrank K Z ≤ finrank K (A ⊔ Z : Submodule K E) ∧
      rowKappa T C 0 i + u + 1 ≤ i ∧ i ≤ rowKappa T C 0 i + g + 1 := by
  let L := rowGraph T 0
  let P := rowPrefix K n
  let A := L i ⊓ C
  let Y := C ⊓ Z
  let u := rowIngress T 0 a c
  have image : A = (P i ⊓ R).map B := h.image i
  obtain ⟨coupled,_,_,_,_,read,_⟩ := h.plateau start ac endCut flat
  -- A row supplied at the ending cut can be moved to the starting cut
  -- modulo Y, preserving its membership in C and its values on errors.
  have into : L c ⊓ C ≤ A ⊔ Z := by
    intro v hv
    obtain ⟨w,hw,z,hz,rfl⟩ := Submodule.mem_sup.mp (coupled hv.1)
    exact Submodule.mem_sup.mpr ⟨w,⟨rowGraph_mono ai hw,(C.add_mem_iff_left hz.1).mp hv.2⟩,
      z,hz.2,rfl⟩
  have gain : u + finrank K Z ≤ finrank K (A ⊔ Z : Submodule K E) := by
    have order := Submodule.finrank_mono (sup_le into (le_sup_right : Z ≤ A ⊔ Z))
    have dim := (L c ⊓ C : Submodule K E).finrank_sup_add_finrank_inf_eq Z
    rw [inf_assoc] at dim
    have level := (L c).finrank_sup_add_finrank_inf_eq Y
    have low := Submodule.finrank_mono (le_sup_right : Y ≤ L c ⊔ Y)
    rw [flat] at read
    dsimp only [rowLevel, rowKappa, L, Y, u] at read dim level low order ⊢
    omega
  have strict : P i ⊓ R < P i ⊓ Z := by
    apply lt_of_le_not_ge (inf_le_inf_left _ rz)
    intro reverse
    have full : P 1 ≤ R := (le_inf (rowPrefix_mono (start.trans_le ai)) mark).trans
      (reverse.trans inf_le_right)
    have miss := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge
      (inf_le_left : P 1 ⊓ C ≤ P 1) (fun v => h.anchor (v.trans inf_le_right)))
    have step := Submodule.finrank_mono (inf_le_inf_right C (inf_le_left : L 1 ≤ P 1))
    have eq : finrank K (L 1 ⊓ C : Submodule K E) = finrank K (P 1 ⊓ R : Submodule K E) := h.rank 1
    rw [inf_eq_left.mpr full] at eq
    exact (not_le_of_gt miss) (eq.ge.trans step)
  have loss := Submodule.finrank_lt_finrank_of_lt strict
  have inc : A ≤ P i := inf_le_left.trans inf_le_left
  have upper := Submodule.finrank_mono (sup_le_sup_right inc Z)
  have size := (P i).finrank_sup_add_finrank_inf_eq Z
  have full : finrank K (P i) = i := rowPrefix_finrank bound
  have rank : rowKappa T C 0 i = finrank K (P i ⊓ R : Submodule K E) := h.rank i
  have paid : i ≤ rowKappa T C 0 i + (g+1) := h.paid i bound
  rw [image] at gain
  rw [image] at upper
  exact ⟨gain, by dsimp only [u,P] at *; omega, by omega⟩

/-- A fully paid ingress detects every error. A zero read means that
the primitive of the error pairs to zero against all supported source
rows, not that its primitive is zero. No division by a weight is used. -/
theorem ResidualBand.weak_plateau_detection (P : ResidualBand K d g)
    (tri : ∀ i j, i.val < j.val → P.B i j = 0)
    (origin : ∀ w ∈ P.W, w 0 = 0) (top : P.TopPaid) :
    let T := P.bandTransport.vecMulLinear
    let B := P.primitiveMatrix.vecMulLinear
    let R := annih P.primitiveSpace
    let C := R.map B
    let f := rowLevel T (C ⊓ annih P.W) 0
    ∀ {a c : ℕ}, 0 < a → a ≤ c → c ≤ d+1 → f a = f c → g ≤ rowIngress T 0 a c →
      ∀ {i : ℕ}, a ≤ i → i ≤ d+1 →
        finrank K P.W = g ∧ rowKappa T C 0 i + g + 1 = i ∧
        ∀ w ∈ P.W, (∀ v ∈ rowPrefix K (d+1) i ⊓ R, row v (P.primitiveMatrix.mulVecLin w) = 0) →
          w = 0 := by
  intro T B R C f a c start ac endCut flat paid i ai bound
  let Z := annih P.W
  let A := (rowPrefix K (d+1) i ⊓ R).map B
  have mark : rowPrefix K (d+1) 1 ≤ Z := by
    intro v hv
    apply mem_annih.mpr
    intro w hw
    rw [row_apply]
    apply Finset.sum_eq_zero
    intro j _
    by_cases eq : j = 0
    · rw [eq,origin w hw,mul_zero]
    · have high : ¬ j.val < 1 := fun lt => eq (Fin.ext (show j.val = 0 by omega))
      rw [mem_rowPrefix.mp hv j high,zero_mul]
  have h := P.anchored_rows (e := 0) tri origin top
  obtain ⟨read,lo,hi⟩ := h.plateau_read (annih_antitone le_sup_left) mark start ac endCut flat ai bound
  have dim : finrank K P.W + finrank K Z = Fintype.card (Fin (d+1)) := finrank_annih _
  have cap : finrank K (A ⊔ Z : Submodule K (Fin (d+1) → K)) ≤ Fintype.card (Fin (d+1)) := by
    simpa only [finrank_fintype_fun_eq_card] using Submodule.finrank_le (A ⊔ Z)
  have size := P.rank
  have both : g + finrank K Z ≤ finrank K (A ⊔ Z : Submodule K (Fin (d+1) → K)) :=
    (Nat.add_le_add_right paid _).trans read
  have full : A ⊔ Z = ⊤ := Submodule.eq_of_le_of_finrank_le le_top (by
    rw [finrank_top, finrank_fintype_fun_eq_card]; omega)
  refine ⟨by omega, ?_, ?_⟩
  · exact le_antisymm ((Nat.add_le_add_right (Nat.add_le_add_left paid _) _).trans lo) hi
  intro w hw test
  have all : ∀ u ∈ A ⊔ Z, row u w = 0 := by
    intro u hu
    obtain ⟨_,⟨v,hv,rfl⟩,z,hz,rfl⟩ := Submodule.mem_sup.mp hu
    have act : row (B v) w = 0 := by
      have e := test v hv
      rw [row_apply, Matrix.mulVecLin_apply, Matrix.dotProduct_mulVec] at e
      exact e
    rw [show row (B v + z) w = row (B v) w + row z w by
      simp only [row_apply, add_dotProduct], act, mem_annih.mp hz w hw, add_zero]
  rw [full] at all
  funext j
  have v := all (Pi.single j 1) Submodule.mem_top
  rwa [row_apply, single_dotProduct, one_mul] at v

/-- An unchanged physical terminal cut pays the rank needed by the
local first-deficient geometry, regardless of the later width. -/
theorem ResidualBand.first_deficient_terminal_rank_of_cut (P : ResidualBand K d g)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid) :
    let T := P.bandTransport.vecMulLinear
    let C := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T (C ⊓ annih P.W)
    e (g+1)=g*g+5*g → g*g+4*g≤rowKappa T C 0 (e (g+1))+1 := by
  intro T C e cut
  let h := P.anchored_rows (e := 0) tri origin top
  have inside : e (g+1)+0≤d+1 := by
    simpa only [Nat.add_zero] using (rowEnd_le (T := T) (Y := C ⊓ annih P.W) (g+1))
  have paid := h.paid _ inside
  change e (g+1)+0≤rowKappa T C 0 (e (g+1))+(g+1) at paid
  omega

/-- The fully paid local terminal rank fixes the physical central
block and detects every error without assuming a total width. -/
theorem ResidualBand.first_deficient_block_of_terminal_rank (P : ResidualBand K d g)
    (tri : ∀ i j, i.val < j.val → P.B i j = 0)
    (origin : ∀ w ∈ P.W, w 0 = 0) (top : P.TopPaid)
    (large : 2 ≤ g) :
    let T := P.bandTransport.vecMulLinear
    let R := annih P.primitiveSpace
    let C := R.map P.primitiveMatrix.vecMulLinear
    let Y := C ⊓ annih P.W
    let e := rowEnd T Y
    rowIngress T 0 (e (g-1)+1) (e g) < g →
    g*g+4*g≤rowKappa T C 0 (e (g+1))+1 →
      finrank K P.W = g ∧ e g+1 = g*g+3*g ∧ e (g+1) = g*g+5*g ∧
      e (g+1) = e g+1+2*g ∧
      rowGraph T 0 (e (g+1)) ≤ rowGraph T 0 (e g+1) ⊔ Y ∧
      ∀ w ∈ P.W, (∀ v ∈ rowPrefix K (d+1) (e g+1) ⊓ R,
        row v (P.primitiveMatrix.mulVecLin w) = 0) → w = 0 := by
  intro T R C Y e short endRank
  have h := P.anchored_rows (e := 0) tri origin top
  obtain ⟨_,ac,_,flat,_,_,_,_,_,_,_,entry,last,paid,_⟩ :=
    h.first_deficient_cuts_of_terminal_rank large endRank short
  have endCut : e (g+1) ≤ d+1 := rowEnd_le _
  have start : 0 < e g+1 := Nat.succ_pos _
  have detect {i : ℕ} (hi : e g+1 ≤ i) (hn : i ≤ d+1) :=
    P.weak_plateau_detection tri origin top start ac endCut flat paid.ge hi hn
  obtain ⟨rank,left,read⟩ := detect le_rfl (ac.trans endCut)
  have right := (detect ac endCut).2.1
  change rowKappa T C 0 (e g+1) = _ at entry
  change rowKappa T C 0 (e (g+1)) = _ at last
  change rowKappa T C 0 (e g+1) + g + 1 = e g+1 at left
  change rowKappa T C 0 (e (g+1)) + g + 1 = e (g+1) at right
  rw [entry] at left
  rw [last] at right
  have inc := (h.plateau start ac endCut flat).1
  refine ⟨rank,?_,?_,?_,inc,read⟩
  all_goals clear * - left right large; omega

/-- In the first-deficient allocation the last central interval has
length 2g and all errors are already detected at its start. Cuts count
the virtual row, so the two physical prefix lengths are one less. -/
theorem ResidualBand.first_deficient_block (P : ResidualBand K d g)
    (tri : ∀ i j, i.val < j.val → P.B i j = 0)
    (origin : ∀ w ∈ P.W, w 0 = 0) (top : P.TopPaid)
    (large : 2 ≤ g) (near : 2*g*g+5*g ≤ d+1) :
    let T := P.bandTransport.vecMulLinear
    let R := annih P.primitiveSpace
    let C := R.map P.primitiveMatrix.vecMulLinear
    let Y := C ⊓ annih P.W
    let e := rowEnd T Y
    rowIngress T 0 (e (g-1)+1) (e g) < g →
      finrank K P.W = g ∧ e g+1 = g*g+3*g ∧ e (g+1) = g*g+5*g ∧
      e (g+1) = e g+1+2*g ∧
      rowGraph T 0 (e (g+1)) ≤ rowGraph T 0 (e g+1) ⊔ Y ∧
      ∀ w ∈ P.W, (∀ v ∈ rowPrefix K (d+1) (e g+1) ⊓ R,
        row v (P.primitiveMatrix.mulVecLin w) = 0) → w = 0 := by
  intro T R C Y e short
  let h := P.anchored_rows (e := 0) tri origin top
  obtain ⟨_,_,_,_,_,_,_,_,_,last,_,_⟩ := h.first_deficient large near short
  change rowKappa T C 0 (e (g+1))=g*g+4*g-1 at last
  have endRank : g*g+4*g≤rowKappa T C 0 (e (g+1))+1 := by omega
  exact P.first_deficient_block_of_terminal_rank tri origin top large short endRank

end RKResearch.Certified.Graded.Chronological
