module

public import RKCert.ReviewedNative.Chronological.AnchoredPrefixErrorWidth
public import RKCert.ReviewedNative.Chronological.AnchoredPrefixRestriction
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

public section

/-! # The actual preceding plateau has at most one unobserved error

On the preceding first-deficient plateau the entire anchored row
graph lies in the primitive image. Both earlier physical prefixes
therefore see at least g−1 of the g errors, and their exact sizes
are the paid ranks plus those visible dimensions. -/

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix Reverse

variable {K : Type*} [Field K] {n d g a b : ℕ}

/-- Restricting a larger prefix error space to an earlier prefix is
onto the earlier error space. -/
theorem prefixErrors_finrank_mono (W : Submodule K (Fin n → K)) (ab : a ≤ b) :
    finrank K (prefixErrors W a) ≤ finrank K (prefixErrors W b) := by
  let R := physicalPrefixRestriction (K := K) (n := n) ab
  have exactMap : (prefixErrors W b).map R = prefixErrors W a := by
    apply le_antisymm
    · rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
      exact ⟨w,hw,rfl⟩
    · rintro _ ⟨w,hw,rfl⟩
      exact ⟨_,⟨w,hw,rfl⟩,rfl⟩
  rw [← exactMap]
  exact Submodule.finrank_map_le _ _

/-- Once the anchored graph is in the primitive image, its level
can cost only errors visible on the same physical prefix. -/
theorem anchored_level_le_visible_errors
    (T : (Fin n → K) →ₗ[K] (Fin n → K))
    (C W : Submodule K (Fin n → K)) {c : ℕ}
    (origin : ∀ w∈W, ∀ i : Fin n, i.val=0 → w i=0)
    (image : rowGraph T 0 c ≤ C) :
    rowLevel T (C ⊓ annih W) 0 c ≤ finrank K (prefixErrors W c) := by
  classical
  let L := rowGraph T 0 c
  let f : PhysicalPrefix n c ↪ Fin n := ⟨Subtype.val,Subtype.val_injective⟩
  let ρ := LinearMap.funLeft K K (Subtype.val : PhysicalPrefix n c → Fin n)
  let E := extendColumn (K := K) f
  let V := (prefixErrors W c).map E
  have Eh (w : PhysicalPrefix n c → K) (i : PhysicalPrefix n c) : E w i.val=w i :=
    f.injective.extend_apply w 0 i
  have Eoff (w : PhysicalPrefix n c → K) (i : Fin n) (hi : i.val=0) : E w i=0 := by
    have no : ¬∃ j, f j=i := by
      rintro ⟨j,rfl⟩
      exact (Nat.ne_of_gt j.property.1) hi
    change Function.extend f w 0 i=0
    rw [Function.extend_apply' _ _ _ no,Pi.zero_apply]
  have pair (u) (hu : u∈L) (w : Fin n → K) (hw : w∈W) :
      row u w = row u (E (ρ w)) := by
    rw [prefix_pairing_omit_origin u w hu.1 (origin w hw),
      prefix_pairing_omit_origin u (E (ρ w)) hu.1 (Eoff _)]
    apply congrArg (row (fun i : PhysicalPrefix n c => u i.val))
    funext i
    exact (Eh (ρ w) i).symm
  have read : L ⊓ annih W = L ⊓ annih V := by
    apply Submodule.ext
    intro u
    constructor
    · rintro ⟨hu,h⟩
      refine ⟨hu,mem_annih.mpr ?_⟩
      rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
      exact (pair u hu w hw).symm.trans (mem_annih.mp h _ hw)
    · rintro ⟨hu,h⟩
      refine ⟨hu,mem_annih.mpr fun w hw => ?_⟩
      exact (pair u hu w hw).trans (mem_annih.mp h _ ⟨ρ w,⟨w,hw,rfl⟩,rfl⟩)
  have lr : rowLevel T (C ⊓ annih W) 0 c + finrank K (L ⊓ annih W : Submodule K (Fin n → K)) =
      finrank K L := by
    have h := L.finrank_sup_add_finrank_inf_eq (C ⊓ annih W)
    have le := Submodule.finrank_mono (le_sup_right : C ⊓ annih W ≤ L ⊔ (C ⊓ annih W))
    have inter : L ⊓ (C ⊓ annih W) = L ⊓ annih W := by
      rw [← inf_assoc,inf_eq_left.mpr image]
    have eq : finrank K (L ⊔ (C ⊓ annih W) : Submodule K (Fin n → K)) +
        finrank K (L ⊓ annih W : Submodule K (Fin n → K)) =
          finrank K L + finrank K (C ⊓ annih W : Submodule K (Fin n → K)) := by
      rw [← inter]
      exact h
    have level : rowLevel T (C ⊓ annih W) 0 c + finrank K (C ⊓ annih W : Submodule K (Fin n → K)) =
        finrank K (L ⊔ (C ⊓ annih W) : Submodule K (Fin n → K)) := Nat.sub_add_cancel le
    omega
  have cost := L.finrank_sup_add_finrank_inf_eq (annih V)
  have cap := Submodule.finrank_le (L ⊔ annih V)
  have dim := finrank_annih V
  have vcap : finrank K V ≤ finrank K (prefixErrors W c) := Submodule.finrank_map_le _ _
  rw [finrank_fintype_fun_eq_card] at cap
  rw [read] at lr
  omega

private theorem ResidualBand.first_deficient_preceding_error_dimensions_of_terminal_rank
    (P : ResidualBand K d g) (origin : ∀ w∈P.W, w 0=0)
    (top : P.TopPaid) (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 2≤g) :
    let T := P.bandTransport.vecMulLinear
    let C := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C ⊓ annih P.W
    let e := rowEnd T Y
    let a := e (g-2)+1
    let b := e (g-1)
    let u := finrank K (prefixErrors P.W a)
    let v := finrank K (prefixErrors P.W b)
    rowIngress T 0 (e (g-1)+1) (e g) < g →
    g*g+4*g≤rowKappa T C 0 (e (g+1))+1 →
    g-1≤u ∧ u≤v ∧ v≤g ∧
      a-1=(g-1)*(g-1)+u ∧ b-1=g*g-1+v ∧
      b = a+2*(g-1)+(v-u) := by
  classical
  intro T C Y e a b u v short endRank
  let h := P.anchored_rows (e := 0) tri origin top
  obtain ⟨ab,_,level,_,qa,qb,_,cover,_,_,_,_,_,_,_⟩ :=
    h.first_deficient_cuts_of_terminal_rank large endRank short
  change rowKappa T C 0 a=(g-1)*(g-1) at qa
  change rowKappa T C 0 b=g*g-1 at qb
  change rowGraph T 0 b≤C at cover
  have ofA : rowGraph T 0 a≤C := (rowGraph_mono ab).trans cover
  have extOrigin (w) (hw : w∈P.W) (i : Fin (d+1)) (hi : i.val=0) : w i=0 := by
    rw [show i=0 from Fin.ext hi]
    exact origin w hw
  have u0 : g-1≤u := by
    rw [← level]
    exact anchored_level_le_visible_errors T C P.W extOrigin ofA
  have uv : u≤v := prefixErrors_finrank_mono P.W ab
  have vg : v≤g := (Submodule.finrank_map_le _ _).trans P.rank
  have cutB : b≤d+1 := rowEnd_le _
  have startA : 0<a := Nat.succ_pos _
  have aw := P.anchored_prefix_error_width origin top tri startA (ab.trans cutB)
  have bw := P.anchored_prefix_error_width origin top tri (startA.trans_le ab) cutB
  change rowKappa T C 0 a+u=a-1 at aw
  change rowKappa T C 0 b+v=b-1 at bw
  rw [qa] at aw
  rw [qb] at bw
  have sq : (g-1)*(g-1)+2*(g-1)+1=g*g := by
    calc
      _ = ((g-1)+1)*((g-1)+1) := by ring
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1≤g)]
  refine ⟨u0,uv,vg,aw.symm,bw.symm,?_⟩
  have gg : 0<g*g := Nat.mul_pos (by omega) (by omega)
  omega

/-- The unchanged terminal cut already pays the preceding physical
error dimensions; no bound on the size of the remaining bank is needed. -/
theorem ResidualBand.first_deficient_preceding_error_dimensions_at_terminal_cut
    (P : ResidualBand K d g) (origin : ∀ w∈P.W, w 0=0)
    (top : P.TopPaid) (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 2≤g) :
    let T := P.bandTransport.vecMulLinear
    let C := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C ⊓ annih P.W
    let e := rowEnd T Y
    let a := e (g-2)+1
    let b := e (g-1)
    let u := finrank K (prefixErrors P.W a)
    let v := finrank K (prefixErrors P.W b)
    rowIngress T 0 (e (g-1)+1) (e g) < g → e (g+1)=g*g+5*g →
    g-1≤u ∧ u≤v ∧ v≤g ∧
      a-1=(g-1)*(g-1)+u ∧ b-1=g*g-1+v ∧
      b = a+2*(g-1)+(v-u) := by
  intro T C Y e a b u v short cut
  let h := P.anchored_rows (e := 0) tri origin top
  have here : e (g+1)+0≤d+1 := by
    simpa only [Nat.add_zero] using (rowEnd_le (T := T) (Y := Y) (g+1))
  have paid := h.paid (e (g+1)) here
  change e (g+1)+0≤rowKappa T C 0 (e (g+1))+(g+1) at paid
  have endRank : g*g+4*g≤rowKappa T C 0 (e (g+1))+1 := by omega
  exact P.first_deficient_preceding_error_dimensions_of_terminal_rank
    origin top tri large short endRank

/-- Exact physical counts on the preceding plateau in the actual
first-deficient allocation. In both cases with equal error
dimensions, the interval has the full length 2(g−1). The differing
case is necessarily the one-extra-row shortening case. -/
theorem ResidualBand.first_deficient_preceding_error_dimensions_of_two
    (P : ResidualBand K d g) (origin : ∀ w∈P.W, w 0=0)
    (top : P.TopPaid) (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 2≤g) (near : 2*g*g+5*g≤d+1) :
    let T := P.bandTransport.vecMulLinear
    let C := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C ⊓ annih P.W
    let e := rowEnd T Y
    let a := e (g-2)+1
    let b := e (g-1)
    let u := finrank K (prefixErrors P.W a)
    let v := finrank K (prefixErrors P.W b)
    rowIngress T 0 (e (g-1)+1) (e g) < g →
    g-1≤u ∧ u≤v ∧ v≤g ∧
      a-1=(g-1)*(g-1)+u ∧ b-1=g*g-1+v ∧
      b = a+2*(g-1)+(v-u) := by
  intro T C Y e a b u v short
  let h := P.anchored_rows (e := 0) tri origin top
  obtain ⟨_,_,_,_,_,_,_,_,_,endPaid,_,_⟩ := h.first_deficient large near short
  change rowKappa T C 0 (e (g+1))=g*g+4*g-1 at endPaid
  have paid : g*g+4*g≤rowKappa T C 0 (e (g+1))+1 := by omega
  exact P.first_deficient_preceding_error_dimensions_of_terminal_rank origin top tri large short paid

theorem ResidualBand.first_deficient_preceding_error_dimensions
    (P : ResidualBand K d g) (origin : ∀ w∈P.W, w 0=0)
    (top : P.TopPaid) (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (near : 2*g*g+5*g≤d+1) :
    let T := P.bandTransport.vecMulLinear
    let C := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C ⊓ annih P.W
    let e := rowEnd T Y
    let a := e (g-2)+1
    let b := e (g-1)
    let u := finrank K (prefixErrors P.W a)
    let v := finrank K (prefixErrors P.W b)
    rowIngress T 0 (e (g-1)+1) (e g) < g →
    g-1≤u ∧ u≤v ∧ v≤g ∧
      a-1=(g-1)*(g-1)+u ∧ b-1=g*g-1+v ∧
      b = a+2*(g-1)+(v-u) := by
  exact P.first_deficient_preceding_error_dimensions_of_two origin top tri (by omega : 2≤g) near

end RKResearch.Certified.Graded.Chronological
