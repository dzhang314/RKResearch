module

public import RKCert.ReviewedNative.Chronological.AnchoredSupportedKernel
public import RKCert.ReviewedNative.Chronological.AnchoredPrefixDetection
public import RKCert.ReviewedNative.Chronological.AnchoredPencilEndpoint
public import RKCert.ReviewedNative.Chronological.AnchoredClockNoPredecessor
import RKCert.ReviewedNative.ClockBlockDetection
import RKCert.ReviewedNative.Chronological.AnchoredBlockColumns
import Lean.Elab.Tactic.Omega

public section

/-! # Clock geometry of a fully paid supported interval -/

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix Reverse RKCert.Endpoint

private theorem interval_graph_rank {K : Type*} [Field K] {n a c : ℕ}
    (T : (Fin n → K) →ₗ[K] (Fin n → K)) :
    let L := rowGraph T 0 c
    let ρ : (Fin n → K) →ₗ[K] (PhysicalInterval n a c → K) :=
      LinearMap.funLeft K K Subtype.val
    finrank K (L.map ρ)=finrank K L-finrank K (L ⊓ rowPrefix K n a : Submodule K (Fin n → K)) := by
  intro L ρ
  have cut : L ⊓ ρ.ker=L ⊓ rowPrefix K n a := by
    apply le_antisymm
    · rintro v ⟨hv,zero⟩
      refine ⟨hv, mem_rowPrefix.mpr fun i hi => ?_⟩
      by_cases ic : i.val < c
      · exact congrFun (LinearMap.mem_ker.mp zero) ⟨i,Nat.le_of_not_gt hi,ic⟩
      · exact mem_rowPrefix.mp hv.1 i ic
    · rintro v ⟨hv,old⟩
      exact ⟨hv,LinearMap.mem_ker.mpr (funext fun i =>
        mem_rowPrefix.mp old i.val (Nat.not_lt.mpr i.property.1))⟩
  have rk := (ρ.domRestrict L).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
    (L.equivSubtypeMap (ρ.ker.comap L.subtype)).finrank_eq,Submodule.map_comap_subtype,cut] at rk
  omega

private theorem row_image_dual_to_column_kernel {K J : Type*} [Field K] [Fintype J]
    (B : Matrix J J K) : annih B.mulVecLin.ker=LinearMap.range B.vecMulLinear := by
  classical
  have eq : annih (LinearMap.range B.vecMulLinear)=B.mulVecLin.ker := by
    ext v
    constructor
    · intro hv
      apply LinearMap.mem_ker.mpr
      funext i
      have e := mem_annih.mp hv _ (LinearMap.mem_range_self B.vecMulLinear (Pi.single i 1))
      rw [row_apply, dotProduct_comm v, Matrix.vecMulLinear_apply, ← Matrix.dotProduct_mulVec,
        single_dotProduct,one_mul] at e
      exact e
    · intro hv
      apply mem_annih.mpr
      rintro _ ⟨w,rfl⟩
      rw [row_apply,dotProduct_comm v,Matrix.vecMulLinear_apply,← Matrix.dotProduct_mulVec,
        ← Matrix.mulVecLin_apply,LinearMap.mem_ker.mp hv,dotProduct_zero]
  rw [← eq,annih_annih]

private theorem constant_clock_orthogonal {K J : Type*} [Field K] [Fintype J]
    (x : J → K) (v w : J → K) : row (x*v) w=row v (x*w) := by
  simp only [row_apply, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.mul_apply]
  ac_rfl

set_option maxHeartbeats 2200000

private theorem commute_of_range_fiber_lifts {K F : Type*} [Field K] [AddCommGroup F] [Module K F]
    (X D : F →ₗ[K] F) (stable : ∀ v∈D.ker, X v∈D.ker)
    (span : ∀ A : Submodule K F,
      (∀ t : K, LinearMap.range D ⊓ (X-t • LinearMap.id).ker ≤ A) → LinearMap.range D ≤ A)
    (lifts : ∀ t : K, LinearMap.range D ⊓ (X-t • LinearMap.id).ker ≤
      ((X-t • LinearMap.id).ker).map D) :
    ∀ v, D (X v)=X (D v) := by
  let C := (D.comp X-X.comp D).ker
  have kC : D.ker≤C := by
    intro v hv
    apply LinearMap.mem_ker.mpr
    change D (X v)-X (D v)=0
    rw [LinearMap.mem_ker.mp (stable v hv),LinearMap.mem_ker.mp hv,map_zero,sub_self]
  have into : LinearMap.range D≤C.map D := by
    apply span
    intro t v hv
    obtain ⟨w,hw,rfl⟩ := lifts t hv
    have wx : X w=t • w := sub_eq_zero.mp (LinearMap.mem_ker.mp hw)
    have dx : X (D w)=t • D w := sub_eq_zero.mp (LinearMap.mem_ker.mp hv.2)
    refine ⟨w,LinearMap.mem_ker.mpr ?_,rfl⟩
    change D (X w)-X (D w)=0
    rw [wx,dx,map_smul,sub_self]
  intro v
  obtain ⟨w,hw,e⟩ := into (LinearMap.mem_range_self D v)
  have dz : v-w∈D.ker := LinearMap.mem_ker.mpr (by rw [map_sub,e,sub_self])
  have vC : v∈C := by simpa only [sub_add_cancel] using C.add_mem (kC dz) hw
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp vC)

set_option maxHeartbeats 2400000

/-- A fully paid supported interval has the previous terminal clock
kernel and the actual square-zero commuting block geometry. -/
theorem ResidualBand.anchored_supported_terminal_clock_geometry
    {K : Type*} [Field K] {d g a c : ℕ} (P : ResidualBand K d g)
    (tri : ∀ i j, i.val < j.val → P.B i j=0) (origin : ∀ w∈P.W, w 0=0)
    (top : P.TopPaid) (anchor : P.x 0=0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0)
    (a₀ : 0<a) (ac : a≤c) (last : c≤d+1) :
    let T := P.bandTransport.vecMulLinear
    let C := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C ⊓ annih P.W
    let I := PhysicalPrefix (d+1) c
    let D := prefixPrimitive P.primitiveMatrix P.W c
    let A := prefixClock P.x P.W c
    let x := fun i : I => P.x i.val
    let J := PhysicalInterval (d+1) a c
    let B := P.primitiveMatrix.submatrix (Subtype.val : J → Fin (d+1)) Subtype.val
    let y := fun j : J => P.x j.val
    rowLevel T Y 0 a=rowLevel T Y 0 c → g≤rowIngress T 0 a c →
    (∀ u∈D.ker, x*u∈D.ker) ∧
    (g<c-a → finrank K (D.ker ⊓ A.ker : Submodule K (I → K))<g) ∧
    LinearMap.range B.vecMulLinear≤B.vecMulLinear.ker ∧
    (∀ v, B.vecMulLinear (y*v)=y*B.vecMulLinear v) ∧ finrank K B.vecMulLinear.ker=g := by
  classical
  intro T C Y I D A x J B y flat paid
  let L := rowGraph T 0 c
  let Pₐ := rowPrefix K (d+1) a
  let ρ : (Fin (d+1) → K) →ₗ[K] (J → K) := LinearMap.funLeft K K Subtype.val
  let f := physicalIntervalInclusion (n := d+1) (c := c) a₀
  let E := extendColumn (K := K) f
  let M := P.primitiveMatrix
  let X := LinearMap.mulLeft K y
  let U := L.map ρ
  let W := prefixErrors P.W c
  let h := P.anchored_rows (e := 0) tri origin top
  have tri' (i j : Fin (d+1)) (ij : i.val<j.val) : M i j=0 := tri i j ij
  obtain ⟨ker,dim,_⟩ := P.anchored_supported_block_kernel tri origin top a₀ ac last flat paid
  change D.ker=B.mulVecLin.ker.map E at ker
  change finrank K D.ker=g at dim
  have inj : Function.Injective E := by
    intro u v eq
    funext j
    have cell := congrFun eq (f j)
    change Function.extend f u 0 (f j)=Function.extend f v 0 (f j) at cell
    simpa only [f.injective.extend_apply] using cell
  have dimCol : finrank K B.mulVecLin.ker=g := by
    have rk := (Submodule.equivMapOfInjective E inj B.mulVecLin.ker).finrank_eq
    rwa [← ker, dim] at rk
  obtain ⟨flatL,gain,_,quota,_,_,_⟩ := h.plateau a₀ ac last flat
  have u : rowIngress T 0 a c=g := by
    have one : 1≤max 1 (rowLevel T Y 0 a-g) := le_max_left _ _
    change rowIngress T 0 a c + max 1 (rowLevel T Y 0 a-g) + 0 ≤ g+1 at quota
    omega
  have support (b : ℕ) (v : Fin (d+1) → K) (hv : v∈rowPrefix K (d+1) b) :
      P.x*v∈rowPrefix K (d+1) b :=
    mem_rowPrefix.mpr (fun i hi => by rw [Pi.mul_apply,mem_rowPrefix.mp hv i hi,mul_zero])
  have closed : ∀ v∈L ⊔ Pₐ, P.x*v∈L ⊔ Pₐ := by
    intro v hv
    obtain ⟨l,hl,p,hp,rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨w,hw,z,hz,rfl⟩ := Submodule.mem_sup.mp (flatL hl)
    have zl : z∈L := (L.add_mem_iff_right (rowGraph_mono ac hw)).mp hl
    have step : P.x*z∈L := by
      refine ⟨support _ _ zl.1,?_⟩
      change T (P.x*z)∈rowPrefix K (d+1) c
      rw [h.clock _ hz]
      exact (rowPrefix K (d+1) c).sub_mem (support c _ zl.2) zl.1
    rw [mul_add,mul_add]
    exact (L ⊔ Pₐ).add_mem
      ((L ⊔ Pₐ).add_mem (Submodule.mem_sup_right (support a _ hw.1))
        (Submodule.mem_sup_left step)) (Submodule.mem_sup_right (support a _ hp))
  have supρ : (L ⊔ Pₐ).map ρ=U := by
    have killHead : Pₐ.map ρ=⊥ := by
      apply le_antisymm _ bot_le
      rintro _ ⟨v,hv,rfl⟩
      rw [Submodule.mem_bot]
      exact funext fun i => mem_rowPrefix.mp hv i.val (Nat.not_lt.mpr i.property.1)
    rw [Submodule.map_sup,killHead,sup_bot_eq]
  have stableU : ∀ v∈U, y*v∈U := by
    rw [← supρ]
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨P.x*v,closed v hv,rfl⟩
  have fiber (t : K) := (rowFlag_plateau_interval_fiber_scoped P.x T M a c 0 ac
    (by simpa only [Nat.add_zero] using tri') Y
    (by simpa only [Nat.sub_zero,rowGraph,Nat.add_zero] using flatL) h.clock
    (fun v hv => h.recover v (h.yc hv)) t).2.1
  have fiberU (t : K) :
      let H := (X-t • LinearMap.id).ker
      U ⊓ H ≤ H.map B.vecMulLinear ⊓ B.vecMulLinear.ker := by
    intro H
    have f := fiber t
    simp only [Nat.sub_zero] at f
    change ((L ⊔ Pₐ).map ρ ⊓ H : Submodule K (J → K)) ≤ _ at f
    rw [supρ] at f
    exact f.trans (inf_le_inf_right _ (Submodule.map_mono inf_le_left))
  have cover (W : Submodule K (J → K))
      (all : ∀ t : K, U ⊓ (X-t • LinearMap.id).ker ≤ W) : U≤W := by
    rintro _ ⟨v,hv,rfl⟩
    have masks := clock_mask_invariant closed
    have split : assembleBlocks P.x (fun _ => v)=v := by ext i; simp
    rw [← split,assembleBlocks,map_sum]
    apply W.sum_mem
    intro t _
    apply all t
    refine ⟨?_,LinearMap.mem_ker.mpr ?_⟩
    · rw [← supρ]
      exact ⟨_,masks t v (Submodule.mem_sup_left hv),rfl⟩
    · funext j
      change y j*blockMask P.x t v j.val-t*blockMask P.x t v j.val=0
      by_cases eq : y j=t
      · have e : P.x j.val=t := eq
        simp [blockMask,eq,e]
      · have e : P.x j.val≠t := eq
        simp [blockMask,e]
  have into : U≤LinearMap.range B.vecMulLinear := by
    apply cover
    intro t v hv
    obtain ⟨w,_,e⟩ := (fiberU t hv).1
    exact ⟨w,e⟩
  have rankRow := Matrix.rank_transpose B
  rw [Matrix.rank,Matrix.rank,Matrix.mulVecLin_transpose] at rankRow
  have card := physical_block_card ac last
  have rankB := B.mulVecLin.finrank_range_add_finrank_ker
  rw [dimCol,finrank_fintype_fun_eq_card,card,← rankRow] at rankB
  have rkU : finrank K U=c-a-g := by
    obtain ⟨_,payA,_⟩ := P.weak_plateau_detection tri origin top a₀ ac last flat paid le_rfl (ac.trans last)
    obtain ⟨_,payC,_⟩ := P.weak_plateau_detection tri origin top a₀ ac last flat paid ac last
    change rowKappa T C 0 a+g+1=a at payA
    change rowKappa T C 0 c+g+1=c at payC
    have q := interval_graph_rank (a := a) (c := c) T
    change finrank K U=finrank K L-finrank K (L ⊓ Pₐ : Submodule K (Fin (d+1) → K)) at q
    change rowKappa T C 0 c=rowKappa T C 0 a+rowIngress T 0 a c+
      (finrank K L-finrank K (L ⊓ Pₐ : Submodule K (Fin (d+1) → K))) at gain
    rw [u] at gain
    omega
  have rankRowExact : finrank K (LinearMap.range B.vecMulLinear)=c-a-g := by
    change finrank K (LinearMap.range B.vecMulLinear)+g=c-a at rankB
    rw [← rankB,Nat.add_sub_cancel]
  have eqU : U=LinearMap.range B.vecMulLinear :=
    Submodule.eq_of_le_of_finrank_le into (rankRowExact.trans_le rkU.ge)
  have blockStable (v : J → K) (hv : v∈B.mulVecLin.ker) : y*v∈B.mulVecLin.ker := by
    have e := row_image_dual_to_column_kernel B
    rw [← eqU] at e
    rw [← annih_annih B.mulVecLin.ker,e] at hv ⊢
    exact mem_annih.mpr (fun r hr => by
      rw [constant_clock_orthogonal y v r]
      exact mem_annih.mp hv _ (stableU _ hr))
  have stable (v : I → K) (hv : v∈D.ker) : x*v∈D.ker := by
    rw [ker] at hv ⊢
    obtain ⟨u,hu,rfl⟩ := hv
    rw [diagonalClock_extendColumn]
    exact Submodule.mem_map_of_mem (blockStable u hu)
  have blockSquareZero : LinearMap.range B.vecMulLinear≤B.vecMulLinear.ker := by
    rw [← eqU]
    exact cover _ (fun t => (fiberU t).trans inf_le_right)
  let V := ((L ⊓ Pₐ : Submodule K (Fin (d+1) → K)).map T ⊔ Pₐ).map ρ
  have intoKer : V≤B.vecMulLinear.ker := by
    have f := (rowFlag_plateau_interval_fiber_scoped P.x T M a c 0 ac
      (by simpa only [Nat.add_zero] using tri') Y
      (by simpa only [Nat.sub_zero,rowGraph,Nat.add_zero] using flatL) h.clock
      (fun v hv => h.recover v (h.yc hv)) (0:K)).1
    simpa only [V,L,Pₐ,ρ,rowGraph,Nat.sub_zero,Nat.add_zero] using f
  have rowNull : finrank K B.vecMulLinear.ker=g := by
    have q := B.vecMulLinear.finrank_range_add_finrank_ker
    have r := B.mulVecLin.finrank_range_add_finrank_ker
    rw [dimCol,← rankRow] at r
    exact Nat.add_left_cancel (q.trans r.symm)
  have dimV : finrank K V=g := (physicalInterval_ingress_restriction_finrank T ac).trans u
  have exactV : V=B.vecMulLinear.ker :=
    Submodule.eq_of_le_of_finrank_le intoKer (rowNull.trans_le dimV.ge)
  have stableV : ∀ v∈V, y*v∈V := by
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨tl,htl,pa,hpa,rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨l,hl,rfl⟩ := htl
    obtain ⟨v,hv,z,hz,rfl⟩ := Submodule.mem_sup.mp (flatL hl.1)
    have zl : z∈L := (L.add_mem_iff_right (rowGraph_mono ac hv)).mp hl.1
    have zp : z∈Pₐ := (Pₐ.add_mem_iff_right hv.1).mp hl.2
    have xzl : P.x*z∈L := by
      refine ⟨support _ _ zl.1,?_⟩
      change T (P.x*z)∈rowPrefix K (d+1) c
      rw [h.clock _ hz]
      exact (rowPrefix K (d+1) c).sub_mem (support c _ zl.2) zl.1
    refine ⟨T (P.x*z),Submodule.mem_sup_left ⟨_,⟨xzl,support a _ zp⟩,rfl⟩,?_⟩
    funext j
    change T (P.x*z) j.val=y j*(T (v+z) j.val+pa j.val)
    have outside : ¬j.val.val<a := Nat.not_lt.mpr j.property.1
    have vzero : T v j.val=0 :=
      mem_rowPrefix.mp hv.2 j.val (by simpa only [Nat.add_zero] using outside)
    have zzero := mem_rowPrefix.mp zp j.val outside
    have pzero := mem_rowPrefix.mp hpa j.val outside
    rw [h.clock _ hz,map_add,Pi.sub_apply,Pi.mul_apply,Pi.add_apply,vzero,zzero,pzero,
      zero_add,add_zero,sub_zero]
  have blockComm : ∀ v, B.vecMulLinear (y*v)=y*B.vecMulLinear v := by
    have kerClock : ∀ v∈B.vecMulLinear.ker, X v∈B.vecMulLinear.ker := by
      rw [← exactV]
      exact stableV
    apply commute_of_range_fiber_lifts X B.vecMulLinear kerClock
    · rw [← eqU]
      exact cover
    · rw [← eqU]
      exact fun t => (fiberU t).trans inf_le_left
  refine ⟨stable,?_,blockSquareZero,blockComm,rowNull⟩
  intro wide
  have det := (P.weak_plateau_detection tri origin top a₀ ac last flat paid le_rfl
    (ac.trans last)).2.2
  have vis := P.prefix_primitive_disjoint_of_head_read tri origin ac det
  have ontoA := P.prefix_clock_onto anchor origin (fun j => units _ (by omega) (by omega)) c
  change Function.Surjective A at ontoA
  have Adim : finrank K A.ker=g := by
    have dr := (P.anchored_prefix_primitive_duality origin top tri (a₀.trans_le ac) last).2.1
    have qa := A.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr ontoA,finrank_top] at qa
    exact (Nat.add_left_cancel (qa.trans W.finrank_quotient_add_finrank.symm)).trans (dr.symm.trans dim)
  have yes : ∃ j : J, y j≠0 := by
    by_contra! none
    have intoA : (⊤ : Submodule K (J → K)).map E≤A.ker := by
      rintro _ ⟨u,_,rfl⟩
      apply LinearMap.mem_ker.mpr
      change W.mkQ (x*E u)=0
      have wz : y*u=0 := funext fun j => by simp only [Pi.mul_apply,none j,zero_mul,Pi.zero_apply]
      rw [diagonalClock_extendColumn]
      change W.mkQ (E (y*u))=0
      rw [wz,map_zero,map_zero]
    have rk := Submodule.finrank_mono intoA
    rw [← (Submodule.equivMapOfInjective E inj ⊤).finrank_eq,Adim,finrank_top,
      finrank_fintype_fun_eq_card,card] at rk
    exact (not_le_of_gt wide) rk
  obtain ⟨j,jne⟩ := yes
  by_contra! eq
  have same : D.ker ⊓ A.ker=D.ker := Submodule.eq_of_le_of_finrank_le inf_le_left
    (dim.trans_le eq)
  have incl : D.ker ≤ A.ker := same.ge.trans inf_le_right
  have dead (v : J → K) (hv : v∈B.mulVecLin.ker) : y*v=0 := by
    have ex := Submodule.mem_map_of_mem (f := E) hv
    rw [← ker] at ex
    have clk := LinearMap.mem_ker.mp (incl ex)
    have error : x*E v∈W := Submodule.Quotient.mk_eq_zero _ |>.mp clk
    have ze := Submodule.disjoint_def.mp vis _ (stable _ ex) error
    rw [diagonalClock_extendColumn] at ze
    exact inj (ze.trans (map_zero E).symm)
  let H := (LinearMap.mulLeft K y-y j • LinearMap.id : (J → K) →ₗ[K] (J → K)).ker
  have HU : H≤U := by
    intro v hv
    rw [eqU,← row_image_dual_to_column_kernel B]
    apply mem_annih.mpr
    intro u hu
    rw [row_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    have iz := congrFun (LinearMap.mem_ker.mp hv) k
    change y k*v k-y j*v k=0 at iz
    have uz := congrFun (dead u hu) k
    change y k*u k=0 at uz
    by_cases zk : y k=0
    · rw [zk,zero_mul,zero_sub,neg_eq_zero] at iz
      rw [(mul_eq_zero.mp iz).resolve_left jne,zero_mul]
    · rw [(mul_eq_zero.mp uz).resolve_left zk,mul_zero]
  have e := fiber (y j)
  simp only [Nat.sub_zero] at e
  change ((L ⊔ Pₐ).map ρ ⊓ H : Submodule K (J → K)) ≤ _ at e
  rw [supρ] at e
  let v : J → K := Pi.single j 1
  have vh : v∈H := by
    apply LinearMap.mem_ker.mpr
    funext k
    change y k*v k-y j*v k=0
    by_cases h : k=j
    · subst k; exact sub_self _
    · simp [v,Pi.single_eq_of_ne h]
  have reached := e ⟨HU vh,vh⟩
  obtain ⟨u,hu,vu⟩ := reached.1
  have uk := (e ⟨HU hu.1,hu.1⟩).2
  have vz := vu.symm.trans (LinearMap.mem_ker.mp uk)
  have bad : (1:K)=0 := by simpa only [v,Pi.single_eq_same,Pi.zero_apply] using congrFun vz j
  exact one_ne_zero bad

/-- The supported primitive kernel is invariant under the actual
diagonal clock. If the interval is wider than the error budget,
its common dead space is strictly smaller. The old interface
is retained from the fully supported block geometry. -/
theorem ResidualBand.anchored_supported_terminal_clock_kernel
    {K : Type*} [Field K] {d g a c : ℕ} (P : ResidualBand K d g)
    (tri : ∀ i j, i.val < j.val → P.B i j=0) (origin : ∀ w∈P.W, w 0=0)
    (top : P.TopPaid) (anchor : P.x 0=0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0)
    (a₀ : 0<a) (ac : a≤c) (last : c≤d+1) :
    let T := P.bandTransport.vecMulLinear
    let C := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C ⊓ annih P.W
    let I := PhysicalPrefix (d+1) c
    let D := prefixPrimitive P.primitiveMatrix P.W c
    let A := prefixClock P.x P.W c
    let x := fun i : I => P.x i.val
    rowLevel T Y 0 a=rowLevel T Y 0 c → g≤rowIngress T 0 a c →
    (∀ u∈D.ker, x*u∈D.ker) ∧
    (g<c-a → finrank K (D.ker ⊓ A.ker : Submodule K (I → K))<g) := by
  intro T C Y I D A x flat paid
  obtain ⟨stable,rank,_,_,_⟩ := P.anchored_supported_terminal_clock_geometry tri origin top
    anchor units a₀ ac last flat paid
  exact ⟨stable,rank⟩

/-- The actual fully supported short interval has a square-zero
commuting primitive and a one-dimensional column quotient. -/
theorem ResidualBand.anchored_supported_short_column_quotient
    {K : Type*} [Field K] {d g a c : ℕ} (P : ResidualBand K d g)
    (tri : ∀ i j, i.val < j.val → P.B i j=0) (origin : ∀ w∈P.W, w 0=0)
    (top : P.TopPaid) (anchor : P.x 0=0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0)
    (a₀ : 0<a) (ac : a≤c) (last : c≤d+1) (g₀ : 0<g) (width : c-a=2*g-1) :
    let T := P.bandTransport.vecMulLinear
    let C := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C ⊓ annih P.W
    let J := PhysicalInterval (d+1) a c
    let B := P.primitiveMatrix.submatrix (Subtype.val : J → Fin (d+1)) Subtype.val
    let y := fun j : J => P.x j.val
    let U := LinearMap.range B.mulVecLin
    let V := B.mulVecLin.ker
    rowLevel T Y 0 a=rowLevel T Y 0 c → g≤rowIngress T 0 a c →
    U≤V ∧ finrank K V=g ∧ finrank K U=g-1 ∧
      finrank K (V ⧸ U.comap V.subtype)=1 ∧
      ∀ v, B.mulVecLin (y*v)=y*B.mulVecLin v := by
  classical
  intro T C Y J B y U V flat paid
  obtain ⟨_,_,inc,comm,dim⟩ :=
    P.anchored_supported_terminal_clock_geometry tri origin top anchor units a₀ ac last flat paid
  obtain ⟨uv,vDim,clock⟩ := block_columns_of_row_square_zero B y ⟨inc,dim,comm⟩
  have count := B.mulVecLin.finrank_range_add_finrank_ker
  rw [vDim,finrank_fintype_fun_eq_card,physical_block_card ac last,width] at count
  have uDim : finrank K U=g-1 := by change finrank K (LinearMap.range B.mulVecLin)=_; omega
  have subDim : finrank K (U.comap V.subtype)=g-1 := by
    have e := (V.equivSubtypeMap (U.comap V.subtype)).finrank_eq
    rw [Submodule.map_comap_subtype,inf_eq_right.mpr uv,uDim] at e
    exact e
  have q := (U.comap V.subtype).finrank_quotient_add_finrank
  rw [subDim] at q
  change finrank K (V ⧸ U.comap V.subtype)+(g-1)=finrank K V at q
  have q' := q.trans (show finrank K V=g from vDim)
  have qDim := Nat.add_right_cancel (q'.trans (show g=1+(g-1) by omega))
  exact ⟨uv,vDim,uDim,qDim,clock⟩

end RKResearch.Certified.Graded.Chronological
