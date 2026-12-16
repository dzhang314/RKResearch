module

public import RKCert.ReviewedNative.Chronological.AnchoredDetection
public import RKCert.ReviewedNative.Chronological.ClockPlateauFiber
public import RKCert.ReviewedNative.Chronological.ScopedClockSaturation
import RKCert.ReviewedNative.ClockBlockDetection
import Mathlib.Tactic.ClearExcept
import Lean.Elab.Tactic.Omega

public section

/-! # A full weak plateau gives commuting square-zero arrows

Work on the kernel of the clock commutator. It already contains all
the new rows and their same-clock preimages. At half dimension there
is no space left outside this kernel. -/

namespace RKResearch.Certified.Graded.Chronological

open Module Reverse RKCert.Endpoint
open scoped Classical Matrix

variable {K : Type*} [Field K] {n g d : ℕ}

local notation "E" => Fin n → K

/-- The actual physical indices of an interval account for exactly its width. -/
theorem physical_block_card {a c : ℕ} (ac : a ≤ c) (endCut : c ≤ n) :
    Fintype.card {i : Fin n // a ≤ i.val ∧ i.val < c} = c-a := by
  let e : {i : Fin n // a ≤ i.val ∧ i.val < c} ≃ Fin (c-a) :=
    { toFun := fun i => ⟨i.val.val-a, by have := i.property; omega⟩
      invFun := fun i => ⟨⟨a+i.val,by omega⟩,by dsimp only; omega⟩
      left_inv := fun i => Subtype.ext (Fin.ext (Nat.add_sub_of_le i.property.1))
      right_inv := fun i => Fin.ext (Nat.add_sub_cancel_left a i.val) }
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

private theorem interval_rank {a c : ℕ} (ac : a ≤ c) (L : Submodule K E)
    (support : L ≤ rowPrefix K n c) :
    let J := {i : Fin n // a ≤ i.val ∧ i.val < c}
    let ρ : E →ₗ[K] (J → K) := LinearMap.funLeft K K Subtype.val
    finrank K ((L ⊔ rowPrefix K n a).map ρ) =
      finrank K L - finrank K (L ⊓ rowPrefix K n a : Submodule K E) := by
  intro J ρ
  let P := rowPrefix K n a
  let V := L ⊔ P
  have inside : V ≤ rowPrefix K n c := sup_le support (rowPrefix_mono ac)
  have cut : V ⊓ ρ.ker = P := by
    apply le_antisymm
    · intro v hv
      apply mem_rowPrefix.mpr
      intro j hj
      by_cases h : j.val < c
      · exact congrFun (LinearMap.mem_ker.mp hv.2) ⟨j,le_of_not_gt hj,h⟩
      · exact mem_rowPrefix.mp (inside hv.1) j h
    · refine le_inf le_sup_right ?_
      intro v hv
      apply LinearMap.mem_ker.mpr
      funext i
      exact mem_rowPrefix.mp hv i.val (not_lt.mpr i.property.1)
  have count := (ρ.domRestrict V).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    (V.equivSubtypeMap (ρ.ker.comap V.subtype)).finrank_eq, Submodule.map_comap_subtype, cut] at count
  have size := L.finrank_sup_add_finrank_inf_eq P
  dsimp only [V,P] at count size
  omega

/-- If a carrier of twice the local rank contains the new rows and
the actual transported-source scope, the interval saturates that
carrier. The carrier need not initially be known to be clock-stable
or primitive-stable. -/
theorem AnchoredRows.full_block_in_carrier (x : E) (T : E →ₗ[K] E) (M : Matrix (Fin n) (Fin n) K)
    {R C Y : Submodule K E} (h : AnchoredRows g 0 x T M.vecMulLinear R C Y)
    (lower : ∀ i j, i.val < j.val → M i j = 0)
    {a c k : ℕ} (start : 0 < a) (ac : a ≤ c) (endCut : c ≤ n)
    (flat : rowLevel T Y 0 a = rowLevel T Y 0 c)
    (dense : rowKappa T C 0 c = rowKappa T C 0 a + 2*k)
    (quota : rowIngress T 0 a c ≤ k) :
    let J := {i : Fin n // a ≤ i.val ∧ i.val < c}
    let y : J → K := fun j => x j.val
    let D := (M.submatrix (Subtype.val : J → Fin n) (Subtype.val : J → Fin n)).vecMulLinear
    let ρ : E →ₗ[K] (J → K) := LinearMap.funLeft K K Subtype.val
    let X := LinearMap.mulLeft K y
    let U := (rowGraph T 0 c ⊔ rowPrefix K n a).map ρ
    let S := (rowPrefix K n a ⊔ (rowGraph T 0 c).map T).map ρ
    ∀ W : Submodule K (J → K), U ≤ W → S ≤ W → finrank K W = 2*k →
      W ≤ W.comap X ∧ W.map D = U ∧ W ⊓ D.ker = U ∧
      finrank K U = k ∧ W ≤ (D.comp X - X.comp D).ker := by
  intro J y D ρ X U S W uW sW dimW
  let L := rowGraph T 0 c
  let P := rowPrefix K n a
  let V := L ⊔ P
  obtain ⟨inc,gain,split,_,_⟩ := h.plateau start ac endCut flat
  have size : finrank K U = k := by
    have rank : finrank K U = finrank K L - finrank K (L ⊓ P : Submodule K E) :=
      interval_rank ac L inf_le_left
    clear * - rank gain split quota dense
    dsimp only [L,P] at rank
    omega
  have stable (i) (v) (hv : v ∈ rowPrefix K n i) : x*v ∈ rowPrefix K n i :=
    mem_rowPrefix.mpr fun j hj => by rw [Pi.mul_apply,mem_rowPrefix.mp hv j hj,mul_zero]
  have closed : MaskInvariant x V := by
    apply clock_mask_invariant
    intro v hv
    obtain ⟨u,hu,p,hp,rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨w,hw,z,hz,rfl⟩ := Submodule.mem_sup.mp (inc hu)
    have zl : z ∈ L := (L.add_mem_iff_right (rowGraph_mono ac hw)).mp hu
    have step : x*z ∈ L := by
      refine ⟨stable c _ zl.1, ?_⟩
      change T (x*z) ∈ rowPrefix K n c
      rw [h.clock _ hz]
      exact (rowPrefix K n c).sub_mem (stable c _ zl.2) zl.1
    change x*(w+z+p) ∈ V
    rw [mul_add,mul_add]
    exact V.add_mem (V.add_mem (Submodule.mem_sup_right (stable a _ hw.1))
      (Submodule.mem_sup_left step)) (Submodule.mem_sup_right (stable a _ hp))
  have half : 2*finrank K U = finrank K W := by rw [size,dimW]
  obtain ⟨stableW,img,kernel,comm⟩ := scoped_clock_saturation X D U W uW half
    (by
      intro A covers
      rintro _ ⟨v,hv,rfl⟩
      have sum : assembleBlocks x (fun _ => v) = v := by ext i; simp
      rw [← sum,assembleBlocks,map_sum]
      apply A.sum_mem
      intro t _
      refine covers t ⟨⟨_,closed t v hv,rfl⟩,LinearMap.mem_ker.mpr ?_⟩
      funext j
      change x j.val * blockMask x t v j.val - t * blockMask x t v j.val = 0
      by_cases eq : x j.val = t <;> simp [blockMask,eq]
    )
    (by
      intro t
      have fiber := (rowFlag_plateau_interval_fiber_scoped x T M a c 0 ac lower Y inc h.clock
        (fun v hv => h.recover v (h.yc hv)) t).2.1
      exact fiber.trans (inf_le_inf_right _ (Submodule.map_mono (inf_le_inf_left _ sW))))
  exact ⟨stableW,img,kernel,size,comm⟩

/-- On a weak plateau whose full width is twice its ingress
quota, the literal primitive has image equal to its kernel, of
dimension equal to that quota, and commutes with the clock.
The local quota need not equal the global error budget g. -/
theorem AnchoredRows.full_block_of_quota (x : E) (T : E →ₗ[K] E) (M : Matrix (Fin n) (Fin n) K)
    {R C Y : Submodule K E} (h : AnchoredRows g 0 x T M.vecMulLinear R C Y)
    (lower : ∀ i j, i.val < j.val → M i j = 0)
    {a c k : ℕ} (start : 0 < a) (ac : a ≤ c) (endCut : c ≤ n)
    (flat : rowLevel T Y 0 a = rowLevel T Y 0 c)
    (wide : c = a + 2*k) (dense : rowKappa T C 0 c = rowKappa T C 0 a + 2*k)
    (quota : rowIngress T 0 a c ≤ k) :
    let J := {i : Fin n // a ≤ i.val ∧ i.val < c}
    let y : J → K := fun j => x j.val
    let D := (M.submatrix (Subtype.val : J → Fin n) (Subtype.val : J → Fin n)).vecMulLinear
    D.ker = LinearMap.range D ∧ finrank K D.ker = k ∧ ∀ v, D (y*v) = y*D v := by
  intro J y D
  have half : finrank K (⊤ : Submodule K (J → K)) = 2*k := by
    have card : Fintype.card J = c-a := physical_block_card ac endCut
    rw [finrank_top,finrank_fintype_fun_eq_card,card,wide,Nat.add_sub_cancel_left]
  obtain ⟨_,img,kernel,size,comm⟩ :=
    AnchoredRows.full_block_in_carrier x T M h lower start ac endCut flat dense quota ⊤ le_top le_top half
  rw [Submodule.map_top] at img
  rw [top_inf_eq] at kernel
  refine ⟨kernel.trans img.symm,kernel ▸ size,fun v => ?_⟩
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (comm (show v∈(⊤ : Submodule K (J → K)) from Submodule.mem_top)))

/-- On a weak plateau whose growth fills all 2g positions, the literal
primitive block has kernel equal to its image, of dimension g, and
commutes with the clock. Neither conclusion is assumed of the incoming
primitive. -/
theorem AnchoredRows.full_block (x : E) (T : E →ₗ[K] E) (M : Matrix (Fin n) (Fin n) K)
    {R C Y : Submodule K E} (h : AnchoredRows g 0 x T M.vecMulLinear R C Y)
    (lower : ∀ i j, i.val < j.val → M i j = 0)
    {a c : ℕ} (start : 0 < a) (ac : a ≤ c) (endCut : c ≤ n)
    (flat : rowLevel T Y 0 a = rowLevel T Y 0 c)
    (wide : c = a + 2*g) (dense : rowKappa T C 0 c = rowKappa T C 0 a + 2*g) :
    let J := {i : Fin n // a ≤ i.val ∧ i.val < c}
    let y : J → K := fun j => x j.val
    let D := (M.submatrix (Subtype.val : J → Fin n) (Subtype.val : J → Fin n)).vecMulLinear
    D.ker = LinearMap.range D ∧ finrank K D.ker = g ∧ ∀ v, D (y*v) = y*D v := by
  obtain ⟨_,_,_,pay,_,_,_⟩ := h.plateau start ac endCut flat
  have one : 1 ≤ max 1 (rowLevel T Y 0 a-g) := le_max_left _ _
  have quota : rowIngress T 0 a c ≤ g := by omega
  exact AnchoredRows.full_block_of_quota x T M h lower start ac endCut flat wide dense quota

/-- The second central interval in the first-deficient allocation is
a full commuting block at the actual physical indices. -/
theorem ResidualBand.first_deficient_full (P : ResidualBand K d g)
    (tri : ∀ i j, i.val < j.val → P.B i j = 0)
    (origin : ∀ w ∈ P.W, w 0 = 0) (top : P.TopPaid)
    (large : 2 ≤ g) (near : 2*g*g+5*g ≤ d+1) :
    let T := P.bandTransport.vecMulLinear
    let C := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T (C ⊓ annih P.W)
    let J := {i : Fin (d+1) // g*g+3*g ≤ i.val ∧ i.val < g*g+5*g}
    let y : J → K := fun j => P.x j.val
    let D := (P.primitiveMatrix.submatrix (Subtype.val : J → Fin (d+1))
      (Subtype.val : J → Fin (d+1))).vecMulLinear
    rowIngress T 0 (e (g-1)+1) (e g) < g →
      D.ker = LinearMap.range D ∧ finrank K D.ker = g ∧ ∀ v, D (y*v) = y*D v := by
  intro T C e J y D short
  have h := P.anchored_rows (e := 0) tri origin top
  have ac : e g+1 ≤ e (g+1) := (h.weak_two_slack (by omega : g < 2*g) near).1
  have endCut : e (g+1) ≤ d+1 := rowEnd_le _
  obtain ⟨_,left,right,wide,_⟩ := P.first_deficient_block tri origin top large near short
  obtain ⟨_,_,_,_,_,_,_,_,entry,last,_⟩ := h.first_deficient large near short
  obtain ⟨a,c,_⟩ := h.weak_block ac
  have dense : rowKappa T C 0 (e (g+1)) = rowKappa T C 0 (e g+1) + 2*g := by
    change rowKappa T C 0 (e g+1) = _ at entry
    change rowKappa T C 0 (e (g+1)) = _ at last
    rw [entry,last]
    clear * - large
    omega
  have block := AnchoredRows.full_block P.x T P.primitiveMatrix h tri
    (show 0 < e g+1 from Nat.succ_pos _) ac endCut (a.trans c.symm) wide dense
  change e g+1 = _ at left
  change e (g+1) = _ at right
  rw [left,right] at block
  exact block

end RKResearch.Certified.Graded.Chronological
