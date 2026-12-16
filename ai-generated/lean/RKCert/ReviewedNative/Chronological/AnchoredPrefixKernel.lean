module

public import RKCert.ReviewedNative.Chronological.AnchoredBlockColumns
import Mathlib.Tactic.ClearExcept
import Lean.Elab.Tactic.Omega

public section

/-! # The supported primitive kernel at the end of a full block

Use the physical prefix, omitting its virtual coordinate, then take
the quotient by the restricted error space. The row ledger already
gives the full rank needed for the supported-kernel identification. -/

namespace RKResearch.Certified.Graded.Chronological

open Module Reverse
open scoped Matrix

/-- Physical indices below the cut, without the virtual origin. -/
abbrev PhysicalPrefix (n c : ℕ) := {i : Fin n // 0 < i.val ∧ i.val < c}

noncomputable section

variable {K : Type*} [Field K] {n d g : ℕ}

local notation "Stage" => Fin n → K

/-- The error space after restricting to the actual physical prefix. -/
@[expose] def prefixErrors (W : Submodule K Stage) (c : ℕ) :
    Submodule K (PhysicalPrefix n c → K) :=
  W.map (LinearMap.funLeft K K Subtype.val)

/-- The primitive followed by error quotient; no rectangular annihilator
matrix or chosen basis is needed. -/
@[expose] def prefixPrimitive (M : Matrix (Fin n) (Fin n) K) (W : Submodule K Stage)
    (c : ℕ) : (PhysicalPrefix n c → K) →ₗ[K]
      ((PhysicalPrefix n c → K) ⧸ prefixErrors W c) :=
  (prefixErrors W c).mkQ.comp (M.submatrix (Subtype.val : PhysicalPrefix n c → Fin n)
    (Subtype.val : PhysicalPrefix n c → Fin n)).mulVecLin

private theorem physical_card {c : ℕ} (endCut : c ≤ n) :
    Fintype.card (PhysicalPrefix n c) = c-1 := by
  let f : PhysicalPrefix n c ≃ Fin (c-1) :=
    { toFun := fun i => ⟨i.val.val-1, by have := i.property; omega⟩
      invFun := fun i => ⟨⟨1+i.val,by omega⟩,by dsimp only; omega⟩
      left_inv := fun i => Subtype.ext (Fin.ext (Nat.add_sub_of_le i.property.1))
      right_inv := fun i => Fin.ext (Nat.add_sub_cancel_left 1 i.val) }
  exact (Fintype.card_congr f).trans (Fintype.card_fin _)

/-- Removing the virtual origin loses no rank on a supported
row subspace of an anchored image. -/
theorem physical_restrict_injective
    {C A : Submodule K Stage} (inC : A ≤ C) (inside : A ≤ rowPrefix K n c)
    (anchor : ¬ rowPrefix K n 1 ≤ C) :
    Set.InjOn (LinearMap.funLeft K K (Subtype.val : PhysicalPrefix n c → Fin n)) A := by
  have vanish : rowPrefix K n 1 ⊓ C = ⊥ := by
    by_cases hn : 1 ≤ n
    · have rank := rowPrefix_finrank (K := K) hn
      have short := Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_not_ge (inf_le_left : rowPrefix K n 1 ⊓ C ≤ rowPrefix K n 1)
          (fun h => anchor (h.trans inf_le_right)))
      rw [rank] at short
      exact Submodule.finrank_eq_zero.mp (by omega)
    · exact (anchor (fun v _ => show v ∈ C from
        (show v = 0 from funext fun i => False.elim (by have := i.isLt; omega)).symm ▸ C.zero_mem)).elim
  intro v hv w hw eq
  have diff : v-w ∈ rowPrefix K n 1 ⊓ C := by
    have h := A.sub_mem hv hw
    refine ⟨mem_rowPrefix.mpr ?_,inC h⟩
    intro i hi
    by_cases inc : i.val < c
    · exact sub_eq_zero.mpr (congrFun eq ⟨i, by omega,inc⟩)
    · exact mem_rowPrefix.mp (inside h) i inc
  rw [vanish,Submodule.mem_bot] at diff
  exact sub_eq_zero.mp diff

/-- Extend an indexed column by zeros. The direct definition works on
both sides of Mathlib's change to the bundled extension signature. -/
@[expose] noncomputable def extendColumn {ι J : Type*} (f : J ↪ ι) : (J → K) →ₗ[K] (ι → K) where
  toFun := fun v => Function.extend f v 0
  map_add' v w := by
    funext i
    by_cases hit : ∃ j, f j = i
    · obtain ⟨j,rfl⟩ := hit
      simp only [f.injective.extend_apply,Pi.add_apply]
    · simp only [Pi.add_apply,Function.extend_apply' _ _ _ hit,Pi.zero_apply,add_zero]
  map_smul' a v := by
    funext i
    by_cases hit : ∃ j, f j = i
    · obtain ⟨j,rfl⟩ := hit
      simp only [f.injective.extend_apply,Pi.smul_apply,RingHom.id_apply]
    · simp only [Function.extend_apply' _ _ _ hit,Pi.zero_apply,Pi.smul_apply,smul_zero]

private theorem mulVec_extend_sum {ι J : Type*} [Fintype ι] [Fintype J]
    (f : J ↪ ι) (M : Matrix ι ι K) (u : J → K) (i : ι) :
    M.mulVecLin (extendColumn f u) i = ∑ j, M i (f j) * u j := by
  classical
  let F := fun j => M i j * Function.extend f u 0 j
  change (∑ j, F j) = _
  calc
    _ = ∑ j ∈ Finset.univ.map f, F j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro j _ h
      have off : ¬∃ t, f t = j := fun ⟨t,eq⟩ => h (Finset.mem_map.mpr ⟨t,Finset.mem_univ _,eq⟩)
      simp only [F,Function.extend_apply' _ _ _ off,Pi.zero_apply,mul_zero]
    _ = _ := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl (fun j _ => by simp only [F,f.injective.extend_apply])

/-- A supported triangular primitive row restricts to the literal
physical square submatrix, with no virtual-row contribution. -/
theorem physical_row_local
    (M : Matrix (Fin n) (Fin n) K) (tri : ∀ i j, i.val < j.val → M i j = 0)
    {c : ℕ} (v : Stage) (hv : v ∈ rowPrefix K n c) :
    let I := PhysicalPrefix n c
    let ρ : Stage →ₗ[K] (I → K) := LinearMap.funLeft K K Subtype.val
    let L := M.submatrix (Subtype.val : I → Fin n) (Subtype.val : I → Fin n)
    ρ (M.vecMulLinear v) = L.vecMulLinear (ρ v) := by
  classical
  intro I ρ L
  funext i
  change (∑ j, v j * M j i.val) = ∑ j : I, v j.val * M j.val i.val
  have off : (∑ j : {j : Fin n // ¬(0 < j.val ∧ j.val < c)}, v j.val * M j.val i.val)=0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases h : j.val.val < c
    · rw [tri _ _ (by have := i.property.1; have := j.property; omega),mul_zero]
    · rw [mem_rowPrefix.mp hv j.val h,zero_mul]
  have sum := Fintype.sum_subtype_add_sum_subtype (fun j : Fin n => 0 < j.val ∧ j.val < c)
    (fun j => v j * M j i.val)
  rw [off,add_zero] at sum
  exact sum.symm

private theorem restrict_pair {c : ℕ} (v w : Stage) (hv : v ∈ rowPrefix K n c)
    (z : ∀ j : Fin n, j.val = 0 → w j = 0) :
    row v w = row (fun i : PhysicalPrefix n c => v i.val) (fun i => w i.val) := by
  classical
  rw [row_apply,row_apply]
  change (∑ j, v j*w j) = ∑ j : PhysicalPrefix n c, v j.val*w j.val
  have off : (∑ j : {j : Fin n // ¬(0 < j.val ∧ j.val < c)}, v j.val * w j.val)=0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases inc : j.val.val < c
    · rw [z j.val (by have := j.property; omega),mul_zero]
    · rw [mem_rowPrefix.mp hv j.val inc,zero_mul]
  have sum := Fintype.sum_subtype_add_sum_subtype (fun i : Fin n => 0 < i.val ∧ i.val < c)
    (fun j => v j*w j)
  rw [off,add_zero] at sum
  exact sum.symm

private theorem prefix_rank_payment (P : ResidualBand K d g)
    (tri : ∀ i j, i.val < j.val → P.B i j = 0)
    (origin : ∀ w ∈ P.W, w 0 = 0) (top : P.TopPaid)
    {c : ℕ} (endCut : c ≤ d+1)
    (pay : rowKappa P.bandTransport.vecMulLinear
      ((annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear) 0 c + g+1 = c) :
    finrank K (prefixPrimitive P.primitiveMatrix P.W c).ker ≤ g := by
  let I := PhysicalPrefix (d+1) c
  let ρ : (Fin (d+1) → K) →ₗ[K] (I → K) := LinearMap.funLeft K K Subtype.val
  let M := P.primitiveMatrix
  let L := M.submatrix (Subtype.val : I → Fin (d+1)) (Subtype.val : I → Fin (d+1))
  let R := annih P.primitiveSpace
  let C := R.map M.vecMulLinear
  let A := (rowPrefix K (d+1) c ⊓ R).map M.vecMulLinear
  let D := prefixPrimitive M P.W c
  have h := P.anchored_rows (e := 0) tri origin top
  have rep : rowGraph P.bandTransport.vecMulLinear 0 c ⊓ C = A := h.image c
  have inA : A ≤ C := Submodule.map_mono inf_le_right
  have supported : A ≤ rowPrefix K (d+1) c := rep ▸ inf_le_left.trans inf_le_left
  have inject := physical_restrict_injective inA supported h.anchor
  have read : finrank K (A.map ρ) = finrank K A := by
    have inj : Function.Injective (ρ.domRestrict A) :=
      fun v w e => Subtype.ext (inject v.property w.property e)
    have size := LinearMap.finrank_range_of_inj inj
    rwa [LinearMap.range_domRestrict] at size
  have bound : D.ker ≤ annih (A.map ρ) := by
    intro v hv
    apply mem_annih.mpr
    rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
    have err : L.mulVecLin v ∈ prefixErrors P.W c := by
      have hv' := LinearMap.mem_ker.mp hv
      change (prefixErrors P.W c).mkQ (L.mulVecLin v)=0 at hv'
      exact Submodule.Quotient.mk_eq_zero _ |>.mp hv'
    obtain ⟨z,hz,ez⟩ := err
    have z0 (j : Fin (d+1)) (hj : j.val = 0) : z j = 0 := by
      rw [show j=0 from Fin.ext hj]
      exact origin _ hz
    rw [show ρ (M.vecMulLinear w) = L.vecMulLinear (ρ w) from physical_row_local M tri w hw.1,
      row_apply,dotProduct_comm v,Matrix.vecMulLinear_apply,← Matrix.dotProduct_mulVec,
      ← Matrix.mulVecLin_apply,← ez,← row_apply]
    change row (fun i : I => w i.val) (fun i => z i.val)=0
    rw [← restrict_pair w z hw.1 z0]
    exact mem_annih.mp hw.2 _ (Submodule.mem_sup_left hz)
  have size := finrank_annih (A.map ρ)
  have le := Submodule.finrank_mono bound
  have card : Fintype.card I = c-1 := physical_card endCut
  change finrank K (A.map ρ)+finrank K (annih (A.map ρ)) = Fintype.card I at size
  change finrank K (rowGraph P.bandTransport.vecMulLinear 0 c ⊓ C : Submodule K (Fin (d+1) → K)) +
    g+1 = c at pay
  rw [read,card] at size
  rw [rep] at pay
  change finrank K A + g + 1 = c at pay
  change finrank K D.ker ≤ g
  have c' : c-1 = finrank K A + g := by rw [← pay,Nat.add_sub_cancel]
  exact le.trans (Nat.add_left_cancel (size.trans c')).le

/-- A full terminal interval already accounts for the whole kernel
of the physical prefix primitive, after quotienting by the prefix errors. -/
theorem ResidualBand.first_deficient_prefix_kernel (P : ResidualBand K d g)
    (tri : ∀ i j, i.val < j.val → P.B i j = 0)
    (origin : ∀ w ∈ P.W, w 0 = 0) (top : P.TopPaid)
    (large : 2 ≤ g) (near : 2*g*g+5*g ≤ d+1) :
    let T := P.bandTransport.vecMulLinear
    let C := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T (C ⊓ annih P.W)
    let b := g*g+3*g
    let c := g*g+5*g
    let J := {i : Fin (d+1) // b ≤ i.val ∧ i.val < c}
    let D := (P.primitiveMatrix.submatrix (Subtype.val : J → Fin (d+1))
      (Subtype.val : J → Fin (d+1))).mulVecLin
    let f : J ↪ PhysicalPrefix (d+1) c :=
      ⟨fun j => ⟨j.val,by have := j.property.1; omega, j.property.2⟩,
        fun _ _ eq => Subtype.ext (congrArg (fun x : PhysicalPrefix (d+1) c => x.val) eq)⟩
    rowIngress T 0 (e (g-1)+1) (e g) < g →
      let Q := prefixPrimitive P.primitiveMatrix P.W c
      Q.ker = D.ker.map (extendColumn f) ∧ finrank K Q.ker = g := by
  intro T C e b c J D f short Q
  have h := P.anchored_rows (e := 0) tri origin top
  obtain ⟨_,_,_,_,_,_,_,_,_,last,_,_⟩ := h.first_deficient large near short
  obtain ⟨_,_,cut,_⟩ := P.first_deficient_block tri origin top large near short
  obtain ⟨_,dim,_⟩ := P.first_deficient_columns tri origin top large near short
  change e (g+1) = c at cut
  have endCut : c ≤ d+1 := cut ▸ rowEnd_le _
  have pay : rowKappa T C 0 c+g+1=c := by
    change rowKappa T C 0 (e (g+1)) = _ at last
    rw [← cut] at ⊢
    rw [last,cut]
    clear * - large
    dsimp only [c]
    omega
  have least : finrank K Q.ker ≤ g := prefix_rank_payment P tri origin top endCut pay
  let E := extendColumn (K := K) f
  have into : D.ker.map E ≤ Q.ker := by
    rintro _ ⟨v,hv,rfl⟩
    have zero := LinearMap.mem_ker.mp hv
    let M := P.primitiveMatrix.submatrix (Subtype.val : PhysicalPrefix (d+1) c → Fin (d+1))
      (Subtype.val : PhysicalPrefix (d+1) c → Fin (d+1))
    have kill : M.mulVecLin (E v) = 0 := by
      funext i
      change M.mulVecLin (extendColumn f v) i = 0
      rw [mulVec_extend_sum]
      by_cases hit : b ≤ i.val.val
      · exact congrFun zero ⟨i.val,hit,i.property.2⟩
      · refine Finset.sum_eq_zero fun j _ => ?_
        change P.B i.val j.val * v j=0
        rw [tri _ _ ((Nat.lt_of_not_ge hit).trans_le j.property.1),zero_mul]
    apply LinearMap.mem_ker.mpr
    change (prefixErrors P.W c).mkQ (M.mulVecLin (E v))=0
    rw [kill,map_zero]
  have inj : Function.Injective E := by
    intro v w e
    funext j
    have z := congrFun e (f j)
    change Function.extend f v 0 (f j) = Function.extend f w 0 (f j) at z
    simpa only [f.injective.extend_apply] using z
  have rank := (Submodule.equivMapOfInjective E inj D.ker).finrank_eq.symm
  change finrank K D.ker = g at dim
  rw [dim] at rank
  have eq := Submodule.eq_of_le_of_finrank_le into (least.trans rank.ge)
  exact ⟨eq.symm, eq ▸ rank⟩

end

end RKResearch.Certified.Graded.Chronological
