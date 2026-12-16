module

public import RKCert.ReviewedNative.Chronological.AnchoredSupportedKernel
public import RKCert.ReviewedNative.Chronological.AnchoredTerminalClockCap
public import RKCert.ReviewedNative.Chronological.AnchoredPrefixRestriction
import RKCert.ReviewedNative.Chronological.AnchoredBlockColumns
import Lean.Elab.Tactic.Omega

public section

/-! # The codimension-one terminal carrier at second-deficient ingress -/

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix Reverse

set_option maxHeartbeats 2500000

/-- The shorter, deficient second plateau supports (g-1) genuine
commuting kernel directions in the terminal primitive kernel.
The entire kernel still vanishes through the first plateau's
detecting head. In particular the leading no-predecessor
intersection is already zero, before promoting the whole kernel
to be clock invariant. -/
theorem ResidualBand.anchored_second_deficient_clock_subspace_of_two
    {K : Type*} [Field K] {d g a b p c : ℕ} (P : ResidualBand K d g)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0) (large : 2≤g)
    (a₀ : 0<a) (ab : a≤b) (bp : b≤p) (pc : p≤c) (last : c≤d+1)
    (wide : c=p+2*(g-1)) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C₀ ⊓ annih P.W
    rowLevel T₀ Y 0 a=rowLevel T₀ Y 0 b → rowLevel T₀ Y 0 p=rowLevel T₀ Y 0 c →
    g≤rowIngress T₀ 0 a b → rowIngress T₀ 0 p c≤g-1 →
    let I := PhysicalPrefix (d+1) c
    let J := PhysicalInterval (d+1) p c
    let M := P.primitiveMatrix
    let W := prefixErrors P.W c
    let D := prefixPrimitive M P.W c
    let T := prefixClock P.x P.W c
    let H := D.ker ⊓ T.ker
    let x := fun i : I => P.x i.val
    let y := fun j : J => P.x j.val
    let B := (M.submatrix (Subtype.val : J → Fin (d+1)) Subtype.val).mulVecLin
    let E := extendColumn (K := K) (physicalIntervalInclusion (n := d+1) (c := c) (a₀.trans_le (ab.trans bp)))
    let S := B.ker.map E
    B.ker=LinearMap.range B ∧ (∀ v, B (y*v)=y*B v) ∧
    finrank K D.ker=g ∧ finrank K S=g-1 ∧ S≤D.ker ∧
    (∀ v∈S, x*v∈S) ∧
    (∀ v∈D.ker, v ∘ physicalPrefixInclusion (ab.trans (bp.trans pc))=0) ∧
    finrank K (D.ker.map (physicalPrefixRestriction (bp.trans pc)))≤1 ∧
    (∀ z∈H, x*z=0) ∧ finrank K H<g ∧
    Disjoint (D.ker.map T) (H.map W.mkQ) := by
  classical
  intro T₀ C₀ Y flat₁ flat₂ paid quota I J M W D T H x y B E S
  let bc := bp.trans pc
  let ac := ab.trans bc
  let p₀ := a₀.trans_le (ab.trans bp)
  let c₀ := a₀.trans_le ac
  let f := physicalIntervalInclusion (n := d+1) (c := c) p₀
  have extInj : Function.Injective E := by
    intro v w eq
    funext j
    have ej := congrFun eq (f j)
    change Function.extend f v 0 (f j)=Function.extend f w 0 (f j) at ej
    simpa only [f.injective.extend_apply] using ej
  have triM (i j) (e : i.val<j.val) : M i j=0 := tri i j e
  have flag := P.anchored_rows (e := 0) tri origin top
  have detect {i : ℕ} (ai : a ≤ i) (id : i ≤ d+1) :=
    P.weak_plateau_detection tri origin top a₀ ab (bc.trans last) flat₁ paid ai id
  have gp := (detect (ab.trans bp) (pc.trans last)).2.1
  have gc := (detect ac last).2.1
  change rowKappa T₀ C₀ 0 p+g+1=p at gp
  change rowKappa T₀ C₀ 0 c+g+1=c at gc
  have dense : rowKappa T₀ C₀ 0 c=rowKappa T₀ C₀ 0 p+2*(g-1) := by omega
  obtain ⟨block,dimB,comm⟩ := full_block_columns
    (M.submatrix (Subtype.val : J → Fin (d+1)) Subtype.val) y
    (AnchoredRows.full_block_of_quota P.x T₀ M flag triM p₀ pc last flat₂ wide dense quota)
  change B.ker=LinearMap.range B at block
  change finrank K B.ker=g-1 at dimB
  have dimD : finrank K D.ker=g := by
    have w := P.anchored_prefix_error_width origin top tri c₀ last
    have ker := (P.anchored_prefix_primitive_duality origin top tri c₀ last).2.1
    change finrank K D.ker=finrank K W at ker
    change rowKappa T₀ C₀ 0 c+finrank K W=c-1 at w
    omega
  have Tc : Function.Surjective T :=
    P.prefix_clock_onto anchor origin (fun j => units _ (by omega) (by omega)) c
  have dimT : finrank K T.ker=g := by
    have r := T.finrank_range_add_finrank_ker
    have s := D.finrank_range_add_finrank_ker
    have Dc : Function.Surjective D := (P.anchored_prefix_primitive_duality origin top tri c₀ last).2.2
    rw [LinearMap.range_eq_top.mpr Tc,finrank_top] at r
    rw [LinearMap.range_eq_top.mpr Dc,finrank_top,dimD] at s
    omega
  have incl : S≤D.ker := by
    rintro _ ⟨v,hv,rfl⟩
    apply LinearMap.mem_ker.mpr
    change W.mkQ ((M.submatrix (Subtype.val : I → Fin (d+1)) Subtype.val).mulVecLin (E v))=0
    rw [show _=E (B v) from physicalInterval_mulVecLin_extend M triM pc p₀ v,
      LinearMap.mem_ker.mp hv,map_zero,map_zero]
  have stay (v : I → K) (hv : v∈S) : x*v∈S := by
    obtain ⟨u,hu,rfl⟩ := hv
    rw [show x*E u=E (y*u) from diagonalClock_extendColumn f x u]
    apply Submodule.mem_map_of_mem
    apply LinearMap.mem_ker.mpr
    rw [comm,LinearMap.mem_ker.mp hu,mul_zero]
  have rS : finrank K S=g-1 :=
    (Submodule.equivMapOfInjective E extInj B.ker).finrank_eq.symm.trans dimB
  let ι := physicalPrefixRestriction (K := K) (n := d+1) bc
  have supportB := (P.anchored_supported_block_kernel tri origin top a₀ ab (bc.trans last) flat₁ paid).2.2
  have head (z : I → K) (hz : z∈D.ker) : z ∘ physicalPrefixInclusion ac=0 := by
    have across : ι z∈(prefixPrimitive M P.W b).ker := by
      apply LinearMap.mem_ker.mpr
      have eq := congrArg (fun F : (I → K) →ₗ[K] _ => F z) (prefixPrimitive_restrict M triM P.W bc)
      change prefixQuotientRestriction P.W bc (D z)=prefixPrimitive M P.W b (ι z) at eq
      rwa [LinearMap.mem_ker.mp hz,map_zero,eq_comm] at eq
    exact supportB (ι z) across
  have off (v : J → K) : ι (E v)=0 := by
    funext i
    change Function.extend f v 0 (physicalPrefixInclusion bc i)=0
    apply Function.extend_apply' _ _ _
    rintro ⟨j,eq⟩
    have z := congrArg (fun k : I => k.val.val) eq
    exact (Nat.not_lt.mpr (bp.trans j.property.1)) (z.symm ▸ i.property.2)
  have silent : S≤ι.ker := by
    rintro _ ⟨u,_,rfl⟩
    exact LinearMap.mem_ker.mpr (off u)
  have restriction : finrank K (D.ker.map ι)≤1 := by
    have r := (ι.domRestrict D.ker).finrank_range_add_finrank_ker
    rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
      (D.ker.equivSubtypeMap (ι.ker.comap D.ker.subtype)).finrank_eq,
      Submodule.map_comap_subtype,dimD] at r
    have sub : S≤ι.ker ⊓ D.ker := le_inf silent incl
    have low := Submodule.finrank_mono sub
    rw [rS,inf_comm ι.ker D.ker] at low
    omega
  have visible := P.prefixErrors_disjoint_restriction_of_head_read tri origin ac (detect le_rfl (ac.trans last)).2.2
  have noErr {u v : I → K} (hu : u ∘ physicalPrefixInclusion ac=0)
      (hv : v ∘ physicalPrefixInclusion ac=0) (same : T u=W.mkQ v) : x*u=v := by
    have mem : x*u-v∈W := by
      apply (Submodule.Quotient.mk_eq_zero W).mp
      change W.mkQ (x*u-v)=0
      rw [map_sub,show W.mkQ (x*u)=T u from rfl,same,sub_self]
    have zero : x*u-v∈(physicalPrefixRestriction ac).ker := by
      apply LinearMap.mem_ker.mpr
      funext i
      change x (physicalPrefixInclusion ac i)*u (physicalPrefixInclusion ac i)-v (physicalPrefixInclusion ac i)=0
      have ui : u (physicalPrefixInclusion ac i)=0 := congrFun hu i
      have vi : v (physicalPrefixInclusion ac i)=0 := congrFun hv i
      rw [ui,vi,mul_zero,sub_self]
    exact sub_eq_zero.mp (Submodule.disjoint_def.mp visible _ mem zero)
  have dead (v : I → K) (hv : v∈H) : x*v=0 :=
    noErr (head v hv.1) rfl ((LinearMap.mem_ker.mp hv.2).trans (map_zero W.mkQ).symm)
  have live : finrank K H<g := by
    by_contra! le
    have equal : H=D.ker := Submodule.eq_of_le_of_finrank_le inf_le_left (dimD.trans_le le)
    have kerDead (w : J → K) (hw : w∈B.ker) : y*w=0 := by
      have z : E w∈H := equal.symm ▸ incl (Submodule.mem_map_of_mem hw)
      exact extInj ((show E (y*w)=x*E w from (diagonalClock_extendColumn f x w).symm).trans
        ((dead _ z).trans (map_zero E).symm))
    by_cases proper : ∃ j : J, y j≠0
    · obtain ⟨j,hj⟩ := proper
      let v : J → K := Pi.single j 1
      have yv : y*v=(y j) • v := by
        funext k
        by_cases e : k=j
        · subst k; rfl
        · simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,v,Pi.single_eq_of_ne e,mul_zero]
      have Bv : B v∈B.ker := block.symm ▸ LinearMap.mem_range_self B v
      have bv0 : y j • B v=0 := by
        rw [← map_smul,← yv,comm]
        exact kerDead _ Bv
      have vKer : v∈B.ker := LinearMap.mem_ker.mpr ((smul_eq_zero.mp bv0).resolve_left hj)
      have bad := congrFun (kerDead v vKer) j
      exact hj (by simpa only [Pi.mul_apply,v,Pi.single_eq_same,mul_one,Pi.zero_apply] using bad)
    · have allDead (j : J) : y j=0 := by
        by_contra! nz
        exact proper ⟨j,nz⟩
      have equalT : H=T.ker := Submodule.eq_of_le_of_finrank_le inf_le_right (dimT.trans_le le)
      have kill (v : J → K) : B v=0 := by
        have z : y*v=0 := funext fun j => by simp only [Pi.mul_apply,allDead j,zero_mul,Pi.zero_apply]
        have kT : E v∈T.ker := by
          apply LinearMap.mem_ker.mpr
          change W.mkQ (x*E v)=0
          rw [show x*E v=E (y*v) from diagonalClock_extendColumn f x v,z,map_zero,map_zero]
        have kD : E v∈D.ker := equal ▸ (equalT.symm ▸ kT)
        have pd := LinearMap.mem_ker.mp kD
        change W.mkQ ((M.submatrix (Subtype.val : I → Fin (d+1)) Subtype.val).mulVecLin (E v))=0 at pd
        rw [show _=E (B v) from physicalInterval_mulVecLin_extend M triM pc p₀ v] at pd
        have mem : E (B v)∈W := (Submodule.Quotient.mk_eq_zero W).mp pd
        have hide : E (B v)∈(physicalPrefixRestriction ac).ker := by
          apply LinearMap.mem_ker.mpr
          funext i
          exact congrFun (off (B v)) (physicalPrefixInclusion ab i)
        apply extInj
        rw [map_zero]
        exact Submodule.disjoint_def.mp visible _ mem hide
      have b0 : B=0 := LinearMap.ext kill
      rw [block,b0,LinearMap.range_zero,finrank_bot] at dimB
      omega
  refine ⟨block,comm,dimD,rS,incl,stay,head,restriction,dead,live,?_⟩
  apply Submodule.disjoint_def.mpr
  rintro _ ⟨u,hu,rfl⟩ ⟨z,hz,eq⟩
  have same := noErr (head u hu) (head z hz.1) eq.symm
  have z0 : z=0 := by
    funext i
    have zi : x i*z i=0 := congrFun (dead z hz) i
    by_cases xi : x i=0
    · rw [← same,Pi.mul_apply,xi,zero_mul,Pi.zero_apply]
    · exact (mul_eq_zero.mp zi).resolve_left xi
  rw [← eq,z0,map_zero]

theorem ResidualBand.anchored_second_deficient_clock_subspace
    {K : Type*} [Field K] {d g a b p c : ℕ} (P : ResidualBand K d g)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0) (large : 3≤g)
    (a₀ : 0<a) (ab : a≤b) (bp : b≤p) (pc : p≤c) (last : c≤d+1)
    (wide : c=p+2*(g-1)) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C₀ ⊓ annih P.W
    rowLevel T₀ Y 0 a=rowLevel T₀ Y 0 b → rowLevel T₀ Y 0 p=rowLevel T₀ Y 0 c →
    g≤rowIngress T₀ 0 a b → rowIngress T₀ 0 p c≤g-1 →
    let I := PhysicalPrefix (d+1) c
    let J := PhysicalInterval (d+1) p c
    let M := P.primitiveMatrix
    let W := prefixErrors P.W c
    let D := prefixPrimitive M P.W c
    let T := prefixClock P.x P.W c
    let H := D.ker ⊓ T.ker
    let x := fun i : I => P.x i.val
    let y := fun j : J => P.x j.val
    let B := (M.submatrix (Subtype.val : J → Fin (d+1)) Subtype.val).mulVecLin
    let E := extendColumn (K := K) (physicalIntervalInclusion (n := d+1) (c := c) (a₀.trans_le (ab.trans bp)))
    let S := B.ker.map E
    B.ker=LinearMap.range B ∧ (∀ v, B (y*v)=y*B v) ∧
    finrank K D.ker=g ∧ finrank K S=g-1 ∧ S≤D.ker ∧
    (∀ v∈S, x*v∈S) ∧
    (∀ v∈D.ker, v ∘ physicalPrefixInclusion (ab.trans (bp.trans pc))=0) ∧
    finrank K (D.ker.map (physicalPrefixRestriction (bp.trans pc)))≤1 ∧
    (∀ z∈H, x*z=0) ∧ finrank K H<g ∧
    Disjoint (D.ker.map T) (H.map W.mkQ) := by
  exact P.anchored_second_deficient_clock_subspace_of_two anchor origin units top tri (by omega)
    a₀ ab bp pc last wide

end RKResearch.Certified.Graded.Chronological
