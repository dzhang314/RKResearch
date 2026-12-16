module

public import RKCert.ReviewedNative.Chronological.AnchoredSupportedShortZeroFiber
import RKCert.ReviewedNative.Chronological.AnchoredClockNoPredecessor
import Lean.Elab.Tactic.Omega

public section

/-! # Exact primitive image of the supported terminal zero-clock space -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module Reverse

theorem physicalPrefix_zero_image_of_block_subspace
    {K : Type*} [Field K] {n p c : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (tri : ∀ i j, i.val<j.val → M i j=0)
    (clk : Fin n → K) (W : Submodule K (Fin n → K)) (pc : p≤c) (p₀ : 0<p) :
    let I := PhysicalPrefix n c
    let J := PhysicalInterval n p c
    let B := M.submatrix (Subtype.val : J → Fin n) Subtype.val
    let M' := M.submatrix (Subtype.val : I → Fin n) Subtype.val
    let y := fun j : J => clk j.val
    let E := extendColumn (K := K) (physicalIntervalInclusion (n := n) (c := c) p₀)
    let B' := prefixPrimitive M W c
    let T' := prefixClock clk W c
    let H := B'.ker ⊓ T'.ker
    let X := LinearMap.mulLeft K y
    let Z := X.ker.map E
    H≤B.mulVecLin.ker.map E → B.mulVecLin.ker.map E≤B'.ker →
    Disjoint B'.ker (prefixErrors W c) →
    LinearMap.range B.mulVecLin≤B.mulVecLin.ker →
    (∀ v, B.mulVecLin (y*v)=y*B.mulVecLin v) →
    (∀ v∈B.mulVecLin.ker, y*v=0 → ∃ w, y*w=0 ∧ B.mulVecLin w=v) →
    H≤Z ∧ Z≤T'.ker ∧ Z.map M'.mulVecLin=H ∧ 2*finrank K H=finrank K Z := by
  classical
  intro I J B M' y E B' T' H X Z support inside visible square comm preimage
  let f := physicalIntervalInclusion (n := n) (c := c) p₀
  let x := fun i : I => clk i.val
  let V := B.mulVecLin.ker
  let S := V⊓X.ker
  have extClock (v : J → K) : x*E v=E (X v) := diagonalClock_extendColumn f x v
  have inj : Function.Injective E := by
    intro u v eq
    funext j
    have h := congrFun eq (f j)
    change Function.extend f u 0 (f j)=Function.extend f v 0 (f j) at h
    simpa only [f.injective.extend_apply] using h
  have ruled (v : J → K) (hv : v∈X.ker) : B.mulVecLin v∈X.ker := by
    apply LinearMap.mem_ker.mpr
    change y*B.mulVecLin v=0
    rw [← comm,show y*v=0 from LinearMap.mem_ker.mp hv,map_zero]
  have Hdecomp : H=S.map E := by
    apply le_antisymm
    · rintro w ⟨db,tc⟩
      obtain ⟨v,hv,rfl⟩ := support ⟨db,tc⟩
      have stable : X v∈V := LinearMap.mem_ker.mpr
        (by rw [show B.mulVecLin (X v)=y*B.mulVecLin v from comm v,
          LinearMap.mem_ker.mp hv,mul_zero])
      have hx : E (X v)∈B'.ker := inside (Submodule.mem_map_of_mem stable)
      have hz : E (X v)∈prefixErrors W c := by
        apply (Submodule.Quotient.mk_eq_zero _).mp
        have zero := LinearMap.mem_ker.mp tc
        change (prefixErrors W c).mkQ (x*E v)=0 at zero
        change (prefixErrors W c).mkQ (E (X v))=0
        rw [← extClock]
        exact zero
      have zero := Submodule.disjoint_def.mp visible (E (X v)) hx hz
      have dead : v∈X.ker := LinearMap.mem_ker.mpr (inj (zero.trans (map_zero E).symm))
      exact Submodule.mem_map_of_mem ⟨hv,dead⟩
    · rintro _ ⟨v,⟨hv,dead⟩,rfl⟩
      refine ⟨inside (Submodule.mem_map_of_mem hv),LinearMap.mem_ker.mpr ?_⟩
      change (prefixErrors W c).mkQ (x*E v)=0
      rw [extClock,LinearMap.mem_ker.mp dead,map_zero,map_zero]
  have Zinto : Z≤T'.ker := by
    rintro _ ⟨v,hv,rfl⟩
    apply LinearMap.mem_ker.mpr
    change (prefixErrors W c).mkQ (x*E v)=0
    rw [extClock,LinearMap.mem_ker.mp hv,map_zero,map_zero]
  have block : X.ker.map B.mulVecLin=S := by
    apply le_antisymm
    · rintro _ ⟨v,hv,rfl⟩
      exact ⟨square (LinearMap.mem_range_self B.mulVecLin v),ruled _ hv⟩
    · rintro v ⟨pv,xv⟩
      obtain ⟨w,wx,hit⟩ := preimage v pv (LinearMap.mem_ker.mp xv)
      exact ⟨w,LinearMap.mem_ker.mpr wx,hit⟩
  have compat : M'.mulVecLin.comp E=E.comp B.mulVecLin :=
    LinearMap.ext fun v => physicalInterval_mulVecLin_extend M tri pc p₀ v
  have image : Z.map M'.mulVecLin=H := by
    change (X.ker.map E).map M'.mulVecLin=H
    rw [← Submodule.map_comp,compat,Submodule.map_comp,block,Hdecomp]
  refine ⟨Hdecomp.symm ▸ Submodule.map_mono (inf_le_right : S≤X.ker),Zinto,image,?_⟩
  have count := finrank_sup_map_add_inf_comap X.ker (⊥ : Submodule K (J → K)) B.mulVecLin
  rw [sup_bot_eq,finrank_bot,add_zero,block] at count
  change finrank K S+finrank K (X.ker⊓V : Submodule K (J → K))=finrank K X.ker at count
  rw [inf_comm X.ker V] at count
  have extRank (R : Submodule K (J → K)) : finrank K (R.map E)=finrank K R :=
    (Submodule.equivMapOfInjective E inj R).finrank_eq.symm
  rw [Hdecomp,show Z=X.ker.map E from rfl,extRank,extRank,two_mul]
  exact count

set_option maxHeartbeats 2200000

/-- A finite nonzero-parameter pencil state cannot precede a
nonzero supported zero-clock target if the earlier primitive
kernel is supported and the errors are visible there. The earlier
head vanishes too, for use with a predecessor in a retained edge. -/
theorem physicalPrefix_no_predecessor_of_supported_earlier
    {K : Type*} [Field K] {n a b c : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (tri : ∀ i j, i.val<j.val → M i j=0)
    (clk : Fin n → K) (W : Submodule K (Fin n → K)) (ab : a≤b) (bc : b≤c)
    (detect : Disjoint (prefixErrors W c) (physicalPrefixRestriction (ab.trans bc)).ker)
    (support : ∀ v∈(prefixPrimitive M W b).ker, v ∘ physicalPrefixInclusion ab=0)
    (μ : K) (muNZ : μ≠0) (u z : PhysicalPrefix n c → K)
    (late : z ∘ physicalPrefixInclusion bc=0)
    (zeroClock : (fun i : PhysicalPrefix n c => clk i.val)*z=0)
    (pencil : prefixClock clk W c u=μ • prefixPrimitive M W c u)
    (next : prefixClock clk W c u=(prefixErrors W c).mkQ z) :
    z=0 ∧ u ∘ physicalPrefixInclusion (ab.trans bc)=0 := by
  let R := prefixQuotientRestriction W bc
  let H := physicalPrefixRestriction (K := K) (n := n) bc
  have t0 : prefixClock clk W b (H u)=0 := by
    have q := congrArg R next
    rw [← LinearMap.comp_apply,show R.comp (prefixClock clk W c)=_ from prefixClock_restrict clk W bc,
      LinearMap.comp_apply,show R ((prefixErrors W c).mkQ z)=_ from prefixQuotientRestriction_mkQ W bc z] at q
    change prefixClock clk W b (H u)=(prefixErrors W b).mkQ (z ∘ physicalPrefixInclusion bc) at q
    rwa [late,map_zero] at q
  have b0 : prefixPrimitive M W b (H u)=0 := by
    have q := congrArg R pencil
    rw [map_smul,← LinearMap.comp_apply,← LinearMap.comp_apply,
      show R.comp (prefixClock clk W c)=_ from prefixClock_restrict clk W bc,
      show R.comp (prefixPrimitive M W c)=_ from prefixPrimitive_restrict M tri W bc,
      LinearMap.comp_apply,LinearMap.comp_apply] at q
    change prefixClock clk W b (H u)=μ • prefixPrimitive M W b (H u) at q
    rw [t0] at q
    exact (smul_eq_zero_iff_right muNZ).mp q.symm
  have u0 : u ∘ physicalPrefixInclusion (ab.trans bc)=0 :=
    support _ (LinearMap.mem_ker.mpr b0)
  let x := fun i : PhysicalPrefix n c => clk i.val
  have diff : x*u-z∈prefixErrors W c := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (prefixErrors W c).mkQ (x*u-z)=0
    rw [map_sub,show (prefixErrors W c).mkQ (x*u)=prefixClock clk W c u from rfl,next,sub_self]
  have headDiff : x*u-z∈(physicalPrefixRestriction (ab.trans bc)).ker := by
    apply LinearMap.mem_ker.mpr
    funext i
    have uz : u (physicalPrefixInclusion (ab.trans bc) i)=0 := congrFun u0 i
    have zz : z (physicalPrefixInclusion (ab.trans bc) i)=0 :=
      congrFun late (physicalPrefixInclusion ab i)
    change x (physicalPrefixInclusion (ab.trans bc) i)*u (physicalPrefixInclusion (ab.trans bc) i)-
      z (physicalPrefixInclusion (ab.trans bc) i)=0
    rw [uz,zz,mul_zero,sub_self]
  have eq : x*u=z := sub_eq_zero.mp (Submodule.disjoint_def.mp detect _ diff headDiff)
  refine ⟨?_,u0⟩
  funext i
  have zc : x i*z i=0 := congrFun zeroClock i
  by_cases xi : x i=0
  · change z i=0
    rw [← eq,Pi.mul_apply,xi,zero_mul]
  · exact (mul_eq_zero.mp zc).resolve_left xi

/-- In the actual supported short terminal plateau, the primitive
maps the supported zero-clock coordinate space exactly onto the
joint pencil kernel. That kernel costs two zero-clock dimensions
per direction. The same coordinate space has no finite nonzero
predecessor through the earlier supported block. -/
theorem ResidualBand.anchored_supported_short_guarded_zero_image
    {K κ β : Type*} [Field K] [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β] [Nonempty β]
    {d g a b p c : ℕ} (P : ResidualBand K d g)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid) (anchor : P.x 0=0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0)
    (a₀ : 0<a) (ab : a≤b) (bp : b≤p) (pc : p≤c) (last : c≤d+1)
    (g₀ : 0<g) (short : c-p=2*g-1)
    (L : ((PhysicalPrefix (d+1) c → K) ⧸ prefixErrors P.W c) ≃ₗ[K] (κ → K))
    (U : Matrix (PhysicalPrefix (d+1) c) β (RatFunc K)) (G : Matrix β β (RatFunc K))
    (inj : Function.Injective U.mulVecLin) (unit : IsUnit G) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C₀ ⊓ annih P.W
    let Q := (L.toLinearMap.comp (prefixErrors P.W c).mkQ).toMatrix'
    let D := (L.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W c)).toMatrix'
    let T := (L.toLinearMap.comp (prefixClock P.x P.W c)).toMatrix'
    rowLevel T₀ Y 0 a=rowLevel T₀ Y 0 b → rowLevel T₀ Y 0 p=rowLevel T₀ Y 0 c →
    g≤rowIngress T₀ 0 a b → g≤rowIngress T₀ 0 p c →
    (∀ j, (fun i => U i j) ∈ rationalPencilKernel T D 0) →
    Q.map (algebraMap K (RatFunc K)) * U.map (parameterShift (1:K)) * G =
      T.map (algebraMap K (RatFunc K)) * U →
    let I := PhysicalPrefix (d+1) c
    let J := PhysicalInterval (d+1) p c
    let M := P.primitiveMatrix
    let M' := M.submatrix (Subtype.val : I → Fin (d+1)) Subtype.val
    let x := fun j : J => P.x j.val
    let f := physicalIntervalInclusion (n := d+1) (c := c) (a₀.trans_le (ab.trans bp))
    let Z := (LinearMap.mulLeft K x).ker.map (extendColumn (K := K) f)
    let B' := prefixPrimitive M P.W c
    let T' := prefixClock P.x P.W c
    let H := B'.ker ⊓ T'.ker
    H≤Z ∧ Z≤T'.ker ∧ Z.map M'.mulVecLin=H ∧ 2*finrank K H≤g ∧
      ∀ (μ : K), μ≠0 → ∀ (u z : I → K), z∈Z →
        T' u=μ • B' u → T' u=(prefixErrors P.W c).mkQ z →
          z=0 ∧ u ∘ physicalPrefixInclusion (ab.trans (bp.trans pc))=0 := by
  classical
  intro T₀ C₀ Y Q D T flat₁ flat₂ paid₁ paid₂ pencil transfer I J M M' x f Z B' T' H
  let bc := bp.trans pc
  let ac := ab.trans bc
  let p₀ := a₀.trans_le (ab.trans bp)
  have read := (P.weak_plateau_detection tri origin top a₀ ab (bc.trans last)
    flat₁ paid₁ le_rfl (ac.trans last)).2.2
  have vis := P.prefix_primitive_disjoint_of_head_read tri origin ac read
  have errAC := P.prefixErrors_disjoint_restriction_of_head_read tri origin ac read
  have supportB := (P.anchored_supported_block_kernel tri origin top a₀ ab
    (bc.trans last) flat₁ paid₁).2.2
  have ker := (P.anchored_supported_block_kernel tri origin top p₀ pc last flat₂ paid₂).1
  obtain ⟨square,_,_,_,comm⟩ :=
    P.anchored_supported_short_column_quotient tri origin top anchor units p₀ pc last g₀ short flat₂ paid₂
  have hit := P.anchored_supported_short_zero_clock_preimage tri origin top anchor units
    a₀ ab bp pc last g₀ short L U G inj unit flat₁ flat₂ paid₁ paid₂ pencil transfer
  obtain ⟨inc,zt,img,dim⟩ := physicalPrefix_zero_image_of_block_subspace M tri P.x P.W pc p₀
      (inf_le_left.trans ker.le) ker.ge vis square comm hit
  have onto : Function.Surjective T' :=
    P.prefix_clock_onto anchor origin (fun j => units _ (by omega) (by omega)) c
  have dimT : finrank K T'.ker=finrank K (prefixErrors P.W c) := by
    have r := T'.finrank_range_add_finrank_ker
    have q := (prefixErrors P.W c).finrank_quotient_add_finrank
    rw [LinearMap.range_eq_top.mpr onto,finrank_top] at r
    exact Nat.add_left_cancel (r.trans q.symm)
  have cap : finrank K (prefixErrors P.W c)≤g := (Submodule.finrank_map_le _ P.W).trans P.rank
  refine ⟨inc,zt,img,dim.le.trans ((Submodule.finrank_mono zt).trans (dimT.le.trans cap)),?_⟩
  intro μ nz u z hz primary step
  obtain ⟨w,wz,rfl⟩ := hz
  let E := extendColumn (K := K) f
  have apart : E w ∘ physicalPrefixInclusion bc=0 := by
    funext i
    change Function.extend f w 0 (physicalPrefixInclusion bc i)=0
    apply Function.extend_apply' _ _ _
    rintro ⟨j,h⟩
    have e := congrArg (fun k : I => k.val.val) h
    exact (Nat.not_lt.mpr j.property.1) (e.symm ▸ i.property.2.trans_le bp)
  have clock0 : (fun i : I => P.x i.val)*E w=0 := by
    change (fun i : I => P.x i.val)*extendColumn f w=0
    rw [diagonalClock_extendColumn]
    change E ((LinearMap.mulLeft K x) w)=0
    rw [LinearMap.mem_ker.mp wz,map_zero]
  exact physicalPrefix_no_predecessor_of_supported_earlier M tri P.x P.W ab bc errAC supportB
    μ nz u (E w) apart clock0 primary step

end RKResearch.Certified.Graded.Chronological
