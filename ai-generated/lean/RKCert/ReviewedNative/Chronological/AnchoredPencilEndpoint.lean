module

public import RKCert.ReviewedNative.Chronological.AnchoredPrefixPencil
import Lean.Elab.Tactic.Omega

public section

namespace RKResearch.Certified.Graded.Chronological

open Module
open scoped Matrix

/-- The physical clock is onto modulo the errors by the paid,
nonconstant divided-power columns. -/
theorem ResidualBand.prefix_clock_onto {K : Type*} [Field K] {d g : ℕ}
    (P : ResidualBand K d g) (xzero : P.x 0 = 0) (origin : ∀ w ∈ P.W, w 0 = 0)
    (units : ∀ j : Fin d, ((j.val+1 : ℕ) : K) ≠ 0) (c : ℕ) :
    Function.Surjective (prefixClock P.x P.W c) := by
  classical
  let S := Fin (d+1)
  let I := PhysicalPrefix (d+1) c
  let W := prefixErrors P.W c
  let ρ : (S → K) →ₗ[K] (I → K) := LinearMap.funLeft K K Subtype.val
  let Q := W.mkQ.comp ρ
  let Y := prefixClock P.x P.W c
  let H : Matrix S S K := Matrix.of P.h
  have onto : Function.Surjective (fun a => H *ᵥ a) :=
    Matrix.mulVec_surjective_iff_isUnit.mpr (Matrix.vecMul_injective_iff_isUnit.mp
      (Matrix.vecMul_injective_iff.mpr P.independent))
  have first (j : Fin d) : P.h 0 j.succ = 0 := by
    have h := origin _ (P.clockDefect j)
    change ((j.val+1 : ℕ) : K)*P.h 0 j.succ - P.x 0*P.h 0 j.castSucc=0 at h
    rw [xzero,zero_mul,sub_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (units j)
  have first₀ : P.h 0 0 ≠ 0 := by
    intro z
    apply P.independent.ne_zero 0
    funext j
    exact Fin.cases z first j
  have rows (j : Fin d) : Q (H.col j.succ) ∈ LinearMap.range Y := by
    let a : K := ((j.val+1 : ℕ) : K)
    have mem : a • ρ (H.col j.succ) - (fun i : I => P.x i.val) * ρ (H.col j.castSucc) ∈ W :=
      Submodule.mem_map_of_mem (f := ρ) (P.clockDefect j)
    have eq := (Submodule.Quotient.mk_eq_zero W).mpr mem
    change W.mkQ (_ - _) = 0 at eq
    rw [map_sub, map_smul, sub_eq_zero] at eq
    have eq' : a • Q (H.col j.succ) = Y (ρ (H.col j.castSucc)) := eq
    refine ⟨a⁻¹ • ρ (H.col j.castSucc),?_⟩
    rw [map_smul,← eq',smul_smul,inv_mul_cancel₀ (units j),one_smul]
  apply LinearMap.range_eq_top.mp
  apply eq_top_iff.mpr
  intro z _
  obtain ⟨w,rfl⟩ := W.mkQ_surjective z
  let f : I ↪ S := ⟨Subtype.val,Subtype.val_injective⟩
  let v := extendColumn (K := K) f w
  have recover : ρ v = w := funext (f.injective.extend_apply w 0)
  have off : v 0 = 0 := by
    change Function.extend f w 0 0 = 0
    have none : ¬∃ j, f j = 0 := by
      rintro ⟨j,e⟩
      exact (Nat.ne_of_gt j.property.1) (congrArg Fin.val e)
    rw [Function.extend_apply' _ _ _ none,Pi.zero_apply]
  obtain ⟨a,ha⟩ := onto v
  change H *ᵥ a = v at ha
  have zero : a 0 = 0 := by
    have z := congrFun ha 0
    change (∑ j, P.h 0 j*a j)=v 0 at z
    rw [Fin.sum_univ_succ,off] at z
    simp only [first,zero_mul,Finset.sum_const_zero,add_zero] at z
    exact (mul_eq_zero.mp z).resolve_left first₀
  have cols : H *ᵥ a = ∑ j : Fin d, a j.succ • H.col j.succ := by
    funext i
    change (∑ j, P.h i j*a j) = _
    rw [Fin.sum_univ_succ,zero,mul_zero,zero_add,Finset.sum_apply]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  change W.mkQ w ∈ Y.range
  rw [← recover,show W.mkQ (ρ v) = Q v from rfl,← ha,cols,map_sum]
  apply Submodule.sum_mem
  intro j _
  rw [map_smul]
  exact Y.range.smul_mem _ (rows j)

/-- A commuting square-zero full block consumes two dimensions per
common zero-clock direction. Rank-nullity is exact on the zero fiber. -/
private theorem full_diagonal_dead_charge {K J : Type*} [Field K] [Fintype J]
    (y : J → K) (D : (J → K) →ₗ[K] (J → K))
    (full : D.ker = LinearMap.range D) (comm : ∀ v, D (y*v) = y*D v) :
    let X := LinearMap.mulLeft K y
    2 * finrank K (D.ker ⊓ X.ker : Submodule K (J → K)) = finrank K X.ker := by
  intro X
  have apart : X.ker ⊓ LinearMap.range X = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨kill,v,rfl⟩
    apply (Submodule.mem_bot K).mpr
    funext j
    have sq := congrFun (LinearMap.mem_ker.mp kill) j
    change y j*(y j*v j)=0 at sq
    change y j*v j=0
    exact (mul_eq_zero.mp sq).elim (fun h => by rw [h,zero_mul]) id
  have cover : X.ker ⊔ LinearMap.range X = ⊤ := by
    have size := X.ker.finrank_sup_add_finrank_inf_eq (LinearMap.range X)
    have dim := X.finrank_range_add_finrank_ker
    rw [apart,finrank_bot,add_zero,add_comm (finrank K X.ker)] at size
    exact Submodule.eq_of_le_of_finrank_le le_top (by rw [finrank_top,size,dim])
  have preserves (v) (hv : v ∈ X.ker) : D v ∈ X.ker := by
    have hv' := LinearMap.mem_ker.mp hv
    apply LinearMap.mem_ker.mpr
    have eq : D (X v) = X (D v) := comm v
    rw [← eq,hv',map_zero]
  have reach : X.ker.map D = D.ker ⊓ X.ker := by
    apply le_antisymm
    · rintro _ ⟨v,hv,rfl⟩
      exact ⟨full.ge (LinearMap.mem_range_self D v),preserves _ hv⟩
    · intro v hv
      obtain ⟨w,hit⟩ := full.le hv.1
      have wTop : w ∈ X.ker ⊔ LinearMap.range X := cover.ge Submodule.mem_top
      obtain ⟨a,ha,_,⟨b,rfl⟩,rfl⟩ := Submodule.mem_sup.mp wTop
      rw [map_add] at hit
      have s : D (X b) ∈ X.ker ⊓ LinearMap.range X := by
        have eq : D (X b) = X (D b) := comm _
        exact ⟨(X.ker.add_mem_iff_right (preserves a ha)).mp (hit ▸ hv.2),⟨_,eq.symm⟩⟩
      rw [apart,Submodule.mem_bot] at s
      rw [s,add_zero] at hit
      exact ⟨a,ha,hit⟩
  have count := finrank_sup_map_add_inf_comap X.ker (⊥ : Submodule K (J → K)) D
  rw [sup_bot_eq,finrank_bot,add_zero,reach] at count
  change finrank K (D.ker ⊓ X.ker : Submodule K (J → K)) +
    finrank K (X.ker ⊓ D.ker : Submodule K (J → K)) = finrank K X.ker at count
  rw [two_mul]
  rw [show (X.ker ⊓ D.ker : Submodule K (J → K)) = D.ker ⊓ X.ker from inf_comm _ _] at count
  exact count

/-- Both endpoint maps needed at the first-deficient terminal pencil:
the clock read is onto and the joint kernel costs two zero-clock
directions per dimension. -/
theorem ResidualBand.first_deficient_pencil_endpoint {K : Type*} [Field K] {d g : ℕ}
    (P : ResidualBand K d g) (xzero : P.x 0 = 0)
    (tri : ∀ i j, i.val < j.val → P.B i j = 0)
    (origin : ∀ w ∈ P.W, w 0 = 0) (top : P.TopPaid)
    (units : ∀ j : Fin d, ((j.val+1 : ℕ) : K) ≠ 0)
    (large : 2 ≤ g) (near : 2*g*g+5*g ≤ d+1) :
    let T := P.bandTransport.vecMulLinear
    let C := (Reverse.annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T (C ⊓ Reverse.annih P.W)
    let c := g*g+5*g
    rowIngress T 0 (e (g-1)+1) (e g) < g →
      let Q := prefixPrimitive P.primitiveMatrix P.W c
      let Y := prefixClock P.x P.W c
      Function.Surjective Y ∧
        2*finrank K (Q.ker ⊓ Y.ker : Submodule K (PhysicalPrefix (d+1) c → K)) ≤ g := by
  classical
  intro T C e c short Q Y
  let b := g*g+3*g
  let J := {i : Fin (d+1) // b ≤ i.val ∧ i.val < c}
  let I := PhysicalPrefix (d+1) c
  let D := (P.primitiveMatrix.submatrix (Subtype.val : J → Fin (d+1))
    (Subtype.val : J → Fin (d+1))).mulVecLin
  let y : J → K := fun j => P.x j.val
  let X := LinearMap.mulLeft K y
  let f : J ↪ I :=
    ⟨fun j => ⟨j.val,by have := j.property.1; omega, j.property.2⟩,
      fun _ _ eq => Subtype.ext (congrArg (fun x : I => x.val) eq)⟩
  let E := extendColumn (K := K) f
  let x : I → K := fun i => P.x i.val
  let W := prefixErrors P.W c
  have onto : Function.Surjective Y := P.prefix_clock_onto xzero origin units c
  obtain ⟨full,_,comm⟩ := P.first_deficient_columns tri origin top large near short
  have block : 2 * finrank K (D.ker ⊓ X.ker : Submodule K (J → K)) = finrank K X.ker :=
    full_diagonal_dead_charge y D full comm
  have ker := (P.first_deficient_prefix_pencil tri origin top large near short).2.2
  change Q.ker ⊓ Y.ker = (D.ker ⊓ X.ker : Submodule K (J → K)).map E at ker
  have inj : Function.Injective E := by
    intro v w eq
    funext j
    have h := congrFun eq (f j)
    change Function.extend f v 0 (f j)= Function.extend f w 0 (f j) at h
    simpa only [f.injective.extend_apply] using h
  have extRank (S : Submodule K (J → K)) : finrank K (S.map E) = finrank K S :=
    (Submodule.equivMapOfInjective E inj S).finrank_eq.symm
  have diag (v : J → K) : x * E v = E (X v) := by
    funext i
    change x i * Function.extend f v 0 i = Function.extend f (X v) 0 i
    by_cases hit : ∃ j, f j = i
    · obtain ⟨j,rfl⟩ := hit
      simp only [f.injective.extend_apply]
      rfl
    · rw [Function.extend_apply' _ _ _ hit,Function.extend_apply' _ _ _ hit,Pi.zero_apply,mul_zero]
  have into : X.ker.map E ≤ Y.ker := by
    rintro _ ⟨v,hv,rfl⟩
    apply LinearMap.mem_ker.mpr
    change W.mkQ (x*E v)=0
    rw [diag,LinearMap.mem_ker.mp hv,map_zero,map_zero]
  have dims : finrank K Y.ker = finrank K W := by
    have rank := Y.finrank_range_add_finrank_ker
    have quot := W.finrank_quotient_add_finrank
    rw [LinearMap.range_eq_top.mpr onto,finrank_top] at rank
    exact Nat.add_left_cancel (rank.trans quot.symm)
  have dimW : finrank K W ≤ g := (Submodule.finrank_map_le _ P.W).trans P.rank
  refine ⟨onto,?_⟩
  rw [ker,extRank,block,← extRank X.ker]
  exact (Submodule.finrank_mono into).trans (dims.le.trans dimW)

end RKResearch.Certified.Graded.Chronological
