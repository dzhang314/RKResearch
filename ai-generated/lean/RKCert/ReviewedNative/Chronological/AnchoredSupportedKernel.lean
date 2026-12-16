module

public import RKCert.ReviewedNative.Chronological.AnchoredPrefixPrimitiveDuality
public import RKCert.ReviewedNative.Chronological.AnchoredPhysicalBlock
import Lean.Elab.Tactic.Omega

public section

/-! # Full ingress supports the entire primitive kernel

The interval itself may be short: it is the transported incoming
subspace, not equality of primitive image and kernel, that pays the
column nullity. -/

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix Reverse

variable {K : Type*} [Field K] {n d g a c : ℕ}

/-- Restricting the transported earlier graph to its physical interval
counts exactly the literal incoming directions. -/
theorem physicalInterval_ingress_restriction_finrank (T : (Fin n → K) →ₗ[K] (Fin n → K))
    (ac : a≤c) :
    let J := PhysicalInterval n a c
    let ρ : (Fin n → K) →ₗ[K] (J → K) := LinearMap.funLeft K K Subtype.val
    finrank K (((rowGraph T 0 c ⊓ rowPrefix K n a : Submodule K (Fin n → K)).map T ⊔
      rowPrefix K n a).map ρ) = rowIngress T 0 a c := by
  intro J ρ
  let L := rowGraph T 0 c
  let P := rowPrefix K n a
  let S := L ⊓ P
  let A := ρ.comp T
  have kill : P.map ρ=⊥ := by
    apply le_antisymm _ bot_le
    rintro _ ⟨v,hv,rfl⟩
    rw [Submodule.mem_bot]
    funext j
    exact mem_rowPrefix.mp hv j.val (Nat.not_lt.mpr j.property.1)
  have cut : S ⊓ A.ker=rowGraph T 0 a := by
    apply le_antisymm
    · intro v hv
      refine ⟨hv.1.2,?_⟩
      change T v ∈ P
      apply mem_rowPrefix.mpr
      intro j hj
      by_cases inc : j.val<c
      · exact congrFun (LinearMap.mem_ker.mp hv.2) ⟨j,Nat.le_of_not_gt hj,inc⟩
      · exact mem_rowPrefix.mp hv.1.1.2 j (by simpa only [Nat.add_zero] using inc)
    · intro v hv
      refine ⟨⟨rowGraph_mono ac hv,hv.1⟩,LinearMap.mem_ker.mpr ?_⟩
      funext j
      exact mem_rowPrefix.mp hv.2 j.val (by simpa only [Nat.add_zero] using Nat.not_lt.mpr j.property.1)
  have rk := (A.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
    (S.equivSubtypeMap (A.ker.comap S.subtype)).finrank_eq,Submodule.map_comap_subtype,cut] at rk
  change finrank K ((S.map T ⊔ P).map ρ)=finrank K S-finrank K (rowGraph T 0 a)
  rw [Submodule.map_sup,kill,sup_bot_eq,← Submodule.map_comp]
  change finrank K (S.map A)=_
  omega

/-- The lower-triangular terminal primitive on a zero-extended
interval is exactly the zero extension of its literal block action. -/
theorem physicalInterval_mulVecLin_extend
    (M : Matrix (Fin n) (Fin n) K) (tri : ∀ i j, i.val<j.val → M i j=0)
    (ac : a≤c) (a₀ : 0<a) :
    let I := PhysicalPrefix n c
    let J := PhysicalInterval n a c
    let B := M.submatrix (Subtype.val : J → Fin n) Subtype.val
    let M' := M.submatrix (Subtype.val : I → Fin n) Subtype.val
    let f := physicalIntervalInclusion (n := n) (c := c) a₀
    ∀ u, M'.mulVecLin (extendColumn f u)=extendColumn f (B.mulVecLin u) := by
  classical
  intro I J B M' f u
  let E := extendColumn (K := K) f
  let h := physicalPrefixInclusion (n := n) ac
  have head : E u ∘ h=0 := by
    funext j
    change Function.extend f u 0 (h j)=0
    apply Function.extend_apply' _ _ _
    rintro ⟨i,eq⟩
    have z := congrArg (fun j : PhysicalPrefix n c => j.val.val) eq
    exact (Nat.not_lt.mpr i.property.1) (z.symm ▸ j.property.2)
  have tail : E u ∘ f=u := funext fun j => f.injective.extend_apply u 0 j
  change M' *ᵥ E u=E (B.mulVecLin u)
  rw [physicalPrefix_mulVec_split ac a₀,head,tail,Matrix.mulVec_zero,zero_add]
  funext i
  by_cases hi : a ≤ i.val.val
  · let j : J := ⟨i.val,hi,i.property.2⟩
    have fi : f j=i := Subtype.ext rfl
    have eval : E (B.mulVecLin u) i=B.mulVecLin u j := by
      rw [← fi]
      exact f.injective.extend_apply _ _ _
    rw [eval]
    rfl
  · have off : ¬∃ j, f j=i := by
      rintro ⟨j,e⟩
      apply hi
      exact (congrArg (fun j : I => j.val.val) e) ▸ j.property.1
    have eval : E (B.mulVecLin u) i=0 := Function.extend_apply' _ _ _ off
    rw [eval]
    change ∑ j : J, M i.val j.val*u j=0
    exact Finset.sum_eq_zero fun j _ => by
      rw [tri _ _ ((Nat.lt_of_not_ge hi).trans_le j.property.1),zero_mul]

private theorem physicalInterval_extend_into_primitive_kernel
    (M : Matrix (Fin n) (Fin n) K) (tri : ∀ i j, i.val<j.val → M i j=0)
    (W : Submodule K (Fin n → K)) (ac : a≤c) (a₀ : 0<a) :
    let J := PhysicalInterval n a c
    let B := M.submatrix (Subtype.val : J → Fin n) Subtype.val
    let f := physicalIntervalInclusion (n := n) (c := c) a₀
    B.mulVecLin.ker.map (extendColumn f) ≤ (prefixPrimitive M W c).ker := by
  classical
  intro J B f w hw
  obtain ⟨u,hu,rfl⟩ := hw
  let M' : Matrix (PhysicalPrefix n c) (PhysicalPrefix n c) K :=
    M.submatrix Subtype.val Subtype.val
  apply LinearMap.mem_ker.mpr
  change (prefixErrors W c).mkQ (M'.mulVecLin (extendColumn f u))=0
  have hit : M'.mulVecLin (extendColumn f u)=extendColumn f (B.mulVecLin u) :=
    physicalInterval_mulVecLin_extend M tri ac a₀ u
  rw [hit,LinearMap.mem_ker.mp hu,map_zero,map_zero]

/-- The actual physical whole-prefix primitive kernel is the
zero extension from a flat interval with fully paid ingress.
In particular the same statement applies when only the second
part of the split is short. -/
theorem ResidualBand.anchored_supported_block_kernel (P : ResidualBand K d g)
    (tri : ∀ i j, i.val<j.val → P.B i j=0) (origin : ∀ w∈P.W, w 0=0)
    (top : P.TopPaid) (a₀ : 0<a) (ac : a≤c) (last : c≤d+1) :
    let T := P.bandTransport.vecMulLinear
    let R := annih P.primitiveSpace
    let C := R.map P.primitiveMatrix.vecMulLinear
    let Y := C ⊓ annih P.W
    let J := PhysicalInterval (d+1) a c
    let B := P.primitiveMatrix.submatrix (Subtype.val : J → Fin (d+1)) Subtype.val
    let f := physicalIntervalInclusion (n := d+1) (c := c) a₀
    let D := prefixPrimitive P.primitiveMatrix P.W c
    rowLevel T Y 0 a=rowLevel T Y 0 c → g≤rowIngress T 0 a c →
      D.ker=B.mulVecLin.ker.map (extendColumn f) ∧
      finrank K D.ker=g ∧
      ∀ w∈D.ker, w ∘ physicalPrefixInclusion ac=0 := by
  classical
  intro T R C Y J B f D flat paid
  let h := P.anchored_rows (e := 0) tri origin top
  let ρ : (Fin (d+1) → K) →ₗ[K] (J → K) := LinearMap.funLeft K K Subtype.val
  let V := (((rowGraph T 0 c ⊓ rowPrefix K (d+1) a : Submodule K (Fin (d+1) → K)).map T) ⊔
    rowPrefix K (d+1) a).map ρ
  have inc := (h.plateau a₀ ac last flat).1
  have tri' (i j : Fin (d+1)) (ij : i.val<j.val) : P.primitiveMatrix i j=0 := tri i j ij
  have fiber := (rowFlag_plateau_interval_fiber_scoped P.x T P.primitiveMatrix a c 0 ac
    (by simpa only [Nat.add_zero] using tri') Y
    (by simpa only [Nat.sub_zero, rowGraph, Nat.add_zero] using inc) h.clock
    (fun v hv => h.recover v (h.yc hv)) (0:K)).1
  have sub : V ≤ B.vecMulLinear.ker := by
    simp only [Nat.sub_zero] at fiber
    exact fiber
  have vr : finrank K V=rowIngress T 0 a c := physicalInterval_ingress_restriction_finrank T ac
  have rankR := Submodule.finrank_mono sub
  rw [vr] at rankR
  have eq := Matrix.rank_transpose B
  rw [Matrix.rank,Matrix.rank,Matrix.mulVecLin_transpose] at eq
  have dr := B.vecMulLinear.finrank_range_add_finrank_ker
  have dc := B.mulVecLin.finrank_range_add_finrank_ker
  rw [eq] at dr
  have dimBlock : g≤finrank K B.mulVecLin.ker :=
    paid.trans (rankR.trans_eq (Nat.add_left_cancel (dr.trans dc.symm)))
  let E := extendColumn (K := K) f
  have inj : Function.Injective E := by
    intro u v e
    funext j
    have z := congrFun e (f j)
    change Function.extend f u 0 (f j) = Function.extend f v 0 (f j) at z
    simpa only [f.injective.extend_apply] using z
  have rk := (Submodule.equivMapOfInjective E inj B.mulVecLin.ker).finrank_eq.symm
  have into : B.mulVecLin.ker.map E≤D.ker :=
    physicalInterval_extend_into_primitive_kernel P.primitiveMatrix tri P.W ac a₀
  have dual := (P.anchored_prefix_primitive_duality origin top tri (a₀.trans_le ac) last).2.1
  have small : finrank K (prefixErrors P.W c)≤finrank K P.W := Submodule.finrank_map_le _ _
  have upper : finrank K D.ker≤g := dual.trans_le (small.trans P.rank)
  have dimInto : g≤finrank K (B.mulVecLin.ker.map E) := dimBlock.trans_eq rk.symm
  have size : finrank K D.ker=g := le_antisymm upper (dimInto.trans (Submodule.finrank_mono into))
  have eqD : B.mulVecLin.ker.map E=D.ker :=
    Submodule.eq_of_le_of_finrank_le into (upper.trans dimInto)
  refine ⟨eqD.symm,size,?_⟩
  rw [← eqD]
  rintro _ ⟨u,_,rfl⟩
  funext j
  change Function.extend f u 0 ((physicalPrefixInclusion ac) j)=0
  apply Function.extend_apply' _ _ _
  rintro ⟨i,eq⟩
  have z := congrArg (fun j : PhysicalPrefix (d+1) c => j.val.val) eq
  exact (Nat.not_lt.mpr i.property.1) (z.symm ▸ j.property.2)

end RKResearch.Certified.Graded.Chronological
