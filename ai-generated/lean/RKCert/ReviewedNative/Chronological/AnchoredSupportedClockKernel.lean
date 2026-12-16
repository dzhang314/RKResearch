module

public import RKCert.ReviewedNative.Chronological.AnchoredSupportedKernel
public import RKCert.ReviewedNative.Chronological.AnchoredPrefixDetection
public import RKCert.ReviewedNative.Chronological.AnchoredPencilEndpoint
public import RKCert.ReviewedNative.Chronological.AnchoredClockNoPredecessor
import RKCert.ReviewedNative.ClockBlockDetection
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

/-- The supported primitive kernel is invariant under the actual
diagonal clock. If the interval is wider than the error budget,
its common dead space is strictly smaller. A short primitive
need not commute with the clock. -/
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
  classical
  intro T C Y I D A x flat paid
  let L := rowGraph T 0 c
  let Pₐ := rowPrefix K (d+1) a
  let J := PhysicalInterval (d+1) a c
  let ρ : (Fin (d+1) → K) →ₗ[K] (J → K) := LinearMap.funLeft K K Subtype.val
  let f := physicalIntervalInclusion (n := d+1) (c := c) a₀
  let E := extendColumn (K := K) f
  let M := P.primitiveMatrix
  let B : Matrix J J K := M.submatrix Subtype.val Subtype.val
  let y : J → K := fun j => P.x j.val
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
  have masks : MaskInvariant P.x (L ⊔ Pₐ) := clock_mask_invariant closed
  have into : U≤LinearMap.range B.vecMulLinear := by
    rintro _ ⟨v,hv,rfl⟩
    have split : assembleBlocks P.x (fun _ => v)=v := by ext i; simp
    rw [← split,assembleBlocks,map_sum]
    apply Submodule.sum_mem
    intro t _
    let H := (LinearMap.mulLeft K y-t • LinearMap.id : (J → K) →ₗ[K] (J → K)).ker
    have atFiber : ρ (blockMask P.x t v)∈H := by
      apply LinearMap.mem_ker.mpr
      funext j
      change y j*blockMask P.x t v j.val-t*blockMask P.x t v j.val=0
      by_cases eq : y j=t
      · have eq' : P.x j.val=t := eq
        simp [blockMask,eq,eq']
      · have eq' : P.x j.val≠t := eq
        simp [blockMask,eq']
    have e := fiber t
    simp only [Nat.sub_zero] at e
    change ((L ⊔ Pₐ).map ρ ⊓ H : Submodule K (J → K)) ≤ _ at e
    have z := e ⟨⟨_,masks t v (Submodule.mem_sup_left hv),rfl⟩,atFiber⟩
    obtain ⟨w,_,eq⟩ := z.1
    exact ⟨w,eq⟩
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
  have eqU : U=LinearMap.range B.vecMulLinear :=
    Submodule.eq_of_le_of_finrank_le into (by rw [rkU]; omega)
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
  refine ⟨stable,?_⟩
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

end RKResearch.Certified.Graded.Chronological
