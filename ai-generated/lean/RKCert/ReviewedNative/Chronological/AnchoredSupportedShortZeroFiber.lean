module

public import RKCert.ReviewedNative.Chronological.AnchoredSupportedShortTransfer
import RKCert.ReviewedNative.Chronological.RationalBlockGrowth
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Lean.Elab.Tactic.Omega

public section

/-! # Last-block zero-clock fibers of a supported short transfer -/

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix Reverse

variable {K : Type*} [Field K]

/-- For a diagonal clock commuting with the primitive, retaining
only the zero-clock coordinates of a candidate preimage leaves
its zero-clock read unchanged, and removes all proper-clock reads. -/
private theorem block_zero_fiber_preimage_of_zero_read
    {J : Type*} [Fintype J] [DecidableEq J] (B : Matrix J J K) (x : J → K)
    (comm : B*diagonal x=diagonal x*B) (v u : J → K) (vZero : x*v=0)
    (read : ∀ i, x i=0 → B.mulVecLin u i=v i) :
    ∃ z, x*z=0 ∧ B.mulVecLin z=v := by
  classical
  let z₀ (i : J) : K := if x i=0 then 1 else 0
  let Z := diagonal z₀
  let S := Z.mulVecLin
  have off (i j : J) (neq : x i≠x j) : B i j=0 := by
    have e := congrArg (fun A : Matrix J J K => A i j) comm
    change (B*diagonal x) i j=(diagonal x*B) i j at e
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm (B i j)] at e
    exact (mul_eq_zero.mp (show (x j-x i)*B i j=0 by rw [sub_mul,e,sub_self])).resolve_left
      (sub_ne_zero.mpr neq.symm)
  have cm : B*Z=Z*B := by
    ext i j
    change (B*diagonal z₀) i j=(diagonal z₀*B) i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases e : x i=x j
    · change B i j*(if x j=0 then 1 else 0)=(if x i=0 then 1 else 0)*B i j
      rw [e,mul_comm]
    · rw [off i j e,zero_mul,mul_zero]
  have bc (u : J → K) : B.mulVecLin (S u)=S (B.mulVecLin u) := by
    have q := congrArg (fun A : Matrix J J K => A.mulVecLin u) cm
    simpa only [S,Matrix.mulVecLin_mul,LinearMap.comp_apply] using q
  have sApply (z : J → K) (i : J) : S z i=z₀ i*z i := Matrix.mulVec_diagonal _ _ _
  have sKeep : S v=v := by
    funext i
    rw [sApply]
    by_cases e : x i=0
    · simp only [z₀,e,ite_true,one_mul]
    · have vi : x i*v i=0 := congrFun vZero i
      rw [(mul_eq_zero.mp vi).resolve_left e,mul_zero]
  refine ⟨S u,?_ ,?_⟩
  · funext i
    change x i*S u i=0
    rw [sApply]
    by_cases e : x i=0
    · rw [e,zero_mul]
    · simp only [z₀,e,ite_false,zero_mul,mul_zero]
  · rw [bc]
    funext i
    rw [sApply,← congrFun sKeep i,sApply]
    by_cases e : x i=0
    · rw [read i e]
    · simp only [z₀,e,ite_false,zero_mul]

private theorem block_zero_fiber_onto_of_proper_quotient
    {J : Type*} [Fintype J] [DecidableEq J] (B : Matrix J J K) (x : J → K)
    (comm : B*diagonal x=diagonal x*B)
    (w : J → K) :
    let V := B.mulVecLin.ker
    let Y := LinearMap.range B.mulVecLin
    finrank K (V ⧸ Y.comap V.subtype)=1 → w∈V → w∉Y →
    (∀ i, x i=0 → w i=0) →
    ∀ v∈V, x*v=0 → ∃ z, x*z=0 ∧ B.mulVecLin z=v := by
  classical
  intro V Y dim wV wY wProper v vV vZero
  let Q := Y.comap V.subtype
  let w' : V := ⟨w,wV⟩
  let v' : V := ⟨v,vV⟩
  let zq := Q.mkQ w'
  have qNZ : zq≠0 := fun zero => wY ((Submodule.Quotient.mk_eq_zero Q).mp zero)
  have spanQ : Submodule.span K {zq}=⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    exact (finrank_span_singleton (K := K) qNZ).trans dim.symm
  have mem : Q.mkQ v'∈Submodule.span K {zq} := spanQ.symm ▸ Submodule.mem_top
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp mem
  have residue : v-a • w∈Y := by
    have zero : Q.mkQ (v'-a • w')=0 := by rw [map_sub,map_smul,ha,sub_self]
    exact (Submodule.Quotient.mk_eq_zero Q).mp zero
  obtain ⟨u,hu⟩ := residue
  refine block_zero_fiber_preimage_of_zero_read B x comm v u vZero ?_
  intro i hi
  have e := congrFun hu i
  change B.mulVecLin u i=v i-a*w i at e
  rwa [wProper i hi,mul_zero,sub_zero] at e

/-- A full commuting block maps its zero-clock fiber onto its
zero-clock primitive kernel. -/
theorem full_block_zero_fiber_preimage
    {J : Type*} [Fintype J] [DecidableEq J] (B : Matrix J J K) (x : J → K)
    (full : B.mulVecLin.ker=LinearMap.range B.mulVecLin)
    (comm : ∀ v, B.mulVecLin (x*v)=x*B.mulVecLin v)
    (v : J → K) (hv : v∈B.mulVecLin.ker) (zero : x*v=0) :
    ∃ z, x*z=0 ∧ B.mulVecLin z=v := by
  have cm : B*diagonal x=diagonal x*B := by
    apply Matrix.toLin'.injective
    change (B*diagonal x).mulVecLin=(diagonal x*B).mulVecLin
    rw [Matrix.mulVecLin_mul,Matrix.mulVecLin_mul]
    apply LinearMap.ext
    intro w
    have d (u : J → K) : (diagonal x).mulVecLin u=x*u :=
      funext fun i => Matrix.mulVec_diagonal _ _ i
    rw [LinearMap.comp_apply,LinearMap.comp_apply,d,d,comm]
  obtain ⟨u,hu⟩ := full ▸ hv
  exact block_zero_fiber_preimage_of_zero_read B x cm v u zero (fun i _ => congrFun hu i)


private theorem affineBlock_clock_residue_class
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (C B : Matrix J J K) (E A : Matrix J I K)
    (u : I → RatFunc K) (v : J → RatFunc K)
    (block : rationalRead C v-(RatFunc.X : RatFunc K) • rationalRead B v =
      rationalRead E u+(RatFunc.X : RatFunc K) • rationalRead A u)
    (regular : ∀ i, (u i).intDegree≤0)
    (cap : ∀ j, (rationalRead C v j).intDegree≤1) :
    let x := (RatFunc.X : RatFunc K)⁻¹ • rationalRead C v
    let Y := LinearMap.range B.mulVecLin
    (infinityResidue ∘ x) - A.mulVecLin (infinityResidue ∘ u)∈Y := by
  classical
  intro x Y
  let Λ := (Module.finBasis K ((J → K) ⧸ Y)).equivFun
  let Q := (Λ.toLinearMap.comp Y.mkQ).toMatrix'
  have qRead : Q.mulVecLin=Λ.toLinearMap.comp Y.mkQ :=
    LinearMap.ext fun v => LinearMap.toMatrix'_mulVec _ v
  have qB : Q*B=0 := by
    apply Matrix.toLin'.injective
    change (Q*B).mulVecLin=(0 : Matrix _ J K).mulVecLin
    rw [Matrix.mulVecLin_mul,Matrix.mulVecLin_zero,qRead]
    apply LinearMap.ext
    intro z
    change Λ (Y.mkQ (B.mulVecLin z))=0
    have zero : Y.mkQ (B.mulVecLin z)=0 :=
      (Submodule.Quotient.mk_eq_zero Y).mpr (LinearMap.mem_range_self B.mulVecLin z)
    rw [zero,map_zero]
  let s : RatFunc K := RatFunc.X⁻¹
  have sdeg : s.intDegree = -1 := by rw [show s=(RatFunc.X : RatFunc K)⁻¹ from rfl,
    RatFunc.intDegree_inv,RatFunc.intDegree_X]
  have rx (j) : (x j).intDegree≤0 := rational_intDegree_mul_le_of_nonneg
    (by decide : (0:ℤ)≤ -1+1) sdeg.le (cap j)
  have scaled : x-rationalRead B v=s • rationalRead E u+rationalRead A u := by
    have sinv : s*(RatFunc.X : RatFunc K)=1 := inv_mul_cancel₀ RatFunc.X_ne_zero
    simpa only [smul_sub,smul_add,smul_smul,sinv,one_smul] using
      congrArg (fun z : J → RatFunc K => s • z) block
  have read : rationalRead Q x =
      s • rationalRead (Q*E) u+rationalRead (Q*A) u := by
    have eq := congrArg (rationalRead Q) scaled
    simpa only [LinearMap.map_sub,LinearMap.map_add,LinearMap.map_smul,← LinearMap.comp_apply,
      ← rationalRead_mul,qB,rationalRead_zero,LinearMap.zero_apply,sub_zero] using eq
  have equal : Q.mulVecLin (infinityResidue ∘ x)=
      Q.mulVecLin (A.mulVecLin (infinityResidue ∘ u)) := by
    funext j
    have ⟨bx,rxj⟩ := rationalRead_regular_residue Q x rx j
    have ⟨ba,raj⟩ := rationalRead_regular_residue (Q*A) u regular j
    have bz := (rationalRead_regular_residue (Q*E) u regular j).1
    have tiny : rationalGrowthBelow s 0 := Or.inr (by rw [sdeg]; decide)
    have small : rationalGrowthBelow (rationalRead Q x j-rationalRead (Q*A) u j) 0 := by
      rw [read,Pi.add_apply,add_sub_cancel_right,Pi.smul_apply,smul_eq_mul]
      simpa only [add_zero] using tiny.mul bz
    have e := infinityResidue_eq_of_below_sub bx ba small
    rw [rxj,raj,Matrix.mulVecLin_mul,LinearMap.comp_apply] at e
    exact e
  apply (Submodule.Quotient.mk_eq_zero Y).mp
  have vanish := sub_eq_zero.mpr equal
  rw [← map_sub,qRead,LinearMap.comp_apply] at vanish
  exact Λ.injective (vanish.trans (map_zero Λ).symm)

set_option maxHeartbeats 2700000

private theorem physicalPrefix_short_zero_fiber_of_clock_cap
    {n p c : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix (Fin n) (Fin n) K) (tri : ∀ i j, i.val<j.val → M i j=0)
    (clk : Fin n → K) (W : Submodule K (Fin n → K)) (pc : p≤c) (p₀ : 0<p)
    (detect : Disjoint (prefixErrors W c) (physicalPrefixRestriction pc).ker)
    (support : ∀ w∈(prefixPrimitive M W c).ker, w ∘ physicalPrefixInclusion pc=0)
    (L : ((PhysicalPrefix n c → K) ⧸ prefixErrors W c) ≃ₗ[K] (κ → K))
    (z : PhysicalPrefix n c → RatFunc K) :
    let I := PhysicalPrefix n p
    let J := PhysicalInterval n p c
    let B := M.submatrix (Subtype.val : J → Fin n) Subtype.val
    let x := fun j : J => clk j.val
    let D := (L.toLinearMap.comp (prefixPrimitive M W c)).toMatrix'
    let T := (L.toLinearMap.comp (prefixClock clk W c)).toMatrix'
    let V := B.mulVecLin.ker
    let Y := LinearMap.range B.mulVecLin
    Y≤V → finrank K (V ⧸ Y.comap V.subtype)=1 →
    (∀ v, B.mulVecLin (x*v)=x*B.mulVecLin v) →
    z∈rationalPencilKernel T D 0 →
    (∀ i : I, (z (physicalPrefixInclusion pc i)).intDegree≤1) →
    (∃ i : I, (z (physicalPrefixInclusion pc i)).intDegree=1) →
    (∀ i, clk i.val≠0 → (z i).intDegree≤2) →
    ∀ v∈V, x*v=0 → ∃ w, x*w=0 ∧ B.mulVecLin w=v := by
  classical
  intro I J B x D T V Y square dim commute pen headCap peak cap
  let h := physicalPrefixInclusion (n := n) pc
  let f := physicalIntervalInclusion (n := n) (c := c) p₀
  let C := diagonal x
  let Λ := (Module.finBasis K ((I → K) ⧸ prefixErrors W p)).equivFun
  let T' := (Λ.toLinearMap.comp (prefixClock clk W p)).toMatrix'
  let D' := (Λ.toLinearMap.comp (prefixPrimitive M W p)).toMatrix'
  let B₀ := M.submatrix (Subtype.val : J → Fin n) (Subtype.val : I → Fin n)
  let B₁ : Matrix I I K := M.submatrix Subtype.val Subtype.val
  let C₁ := diagonal (fun i : I => clk i.val)
  obtain ⟨E,into,exactOn,sectionOn⟩ := exists_physicalPrefix_error_lift W pc detect
  let F := E.toMatrix'.submatrix f id
  let A := B₀-F*B₁
  let s : RatFunc K := RatFunc.X⁻¹
  let u := s • (z ∘ h)
  let v := s • (z ∘ f)
  have nil : B*B=0 := by
    apply Matrix.toLin'.injective
    change (B*B).mulVecLin=(0 : Matrix J J K).mulVecLin
    rw [Matrix.mulVecLin_mul,Matrix.mulVecLin_zero]
    exact LinearMap.ext fun v =>
      LinearMap.mem_ker.mp (square (LinearMap.mem_range_self B.mulVecLin v))
  have clock : C.mulVecLin=LinearMap.mulLeft K x :=
    LinearMap.ext fun v => funext fun j => Matrix.mulVec_diagonal x v j
  have comm : B*C=C*B := by
    apply Matrix.toLin'.injective
    change (B*C).mulVecLin=(C*B).mulVecLin
    rw [Matrix.mulVecLin_mul,Matrix.mulVecLin_mul,clock]
    exact LinearMap.ext commute
  have chartKer : D'.mulVecLin.ker=(prefixPrimitive M W p).ker := by
    have eq : D'.mulVecLin=Λ.toLinearMap.comp (prefixPrimitive M W p) :=
      LinearMap.ext fun v => LinearMap.toMatrix'_mulVec _ v
    rw [eq,LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr Λ.injective)]
  have injectiveRead : Disjoint D'.mulVecLin.ker (Y.mkQ.comp A.mulVecLin).ker := by
    rw [chartKer]
    exact physicalPrefix_supported_quotient_coupling_detect M tri W pc p₀ E into sectionOn support
  have ⟨earlier,raw⟩ : z ∘ h∈rationalPencilKernel T' D' 0 ∧
      rationalRead C (z ∘ f)-(RatFunc.X : RatFunc K) • rationalRead B (z ∘ f)=
        rationalRead (F*C₁) (z ∘ h)+(RatFunc.X : RatFunc K) • rationalRead A (z ∘ h) :=
    physicalPrefix_rational_block_equation M tri clk W pc p₀ L Λ E exactOn z pen
  have block : rationalRead C v-(RatFunc.X : RatFunc K) • rationalRead B v=
      rationalRead (F*C₁) u+(RatFunc.X : RatFunc K) • rationalRead A u := by
    simp only [v,u,LinearMap.map_smul]
    rw [smul_comm (RatFunc.X : RatFunc K) s,smul_comm (RatFunc.X : RatFunc K) s,
      ← smul_sub,← smul_add]
    exact congrArg (fun q : J → RatFunc K => s • q) raw
  have sdeg : s.intDegree = -1 := by rw [show s=(RatFunc.X : RatFunc K)⁻¹ from rfl,
    RatFunc.intDegree_inv,RatFunc.intDegree_X]
  have regular (i : I) : (u i).intDegree≤0 :=
    rational_intDegree_mul_le_of_nonneg (by decide : (0:ℤ)≤ -1+1) sdeg.le (headCap i)
  have clockCap (j : J) : (rationalRead C v j).intDegree≤1 := by
    have base : (rationalRead C (z ∘ f) j).intDegree≤2 := by
      rw [rationalRead_diagonal_apply]
      by_cases xNZ : x j=0
      · rw [xNZ,zero_smul,RatFunc.intDegree_zero]; decide
      · rw [RatFunc.smul_eq_C_mul]
        exact rational_intDegree_mul_le_of_nonneg (by decide) (RatFunc.intDegree_C _).le (cap (f j) xNZ)
    change (rationalRead C (s • (z ∘ f)) j).intDegree≤1
    rw [map_smul,Pi.smul_apply,smul_eq_mul]
    exact rational_intDegree_mul_le_of_nonneg (by decide : (0:ℤ)≤ -1+2) sdeg.le base
  let q := infinityResidue ∘ u
  have qD : q∈D'.mulVecLin.ker :=
    rationalPencil_regular_constant_kernel T' D' u regular (Submodule.smul_mem _ s earlier)
  have qNZ : q≠0 := by
    obtain ⟨i,zDegree⟩ := peak
    have zNZ : z (h i)≠0 := by
      intro hz
      change (z (h i)).intDegree=1 at zDegree
      rw [hz,RatFunc.intDegree_zero] at zDegree
      omega
    have sNZ : s≠0 := inv_ne_zero RatFunc.X_ne_zero
    have uDeg : (u i).intDegree=0 := by
      change (s*z (h i)).intDegree=0
      rw [RatFunc.intDegree_mul sNZ zNZ,sdeg,zDegree]
      decide
    intro zero
    exact infinityResidue_ne_zero_of_degree_zero (mul_ne_zero sNZ zNZ) uDeg (congrFun zero i)
  let w := infinityResidue ∘ (s • rationalRead C v)
  have hdiff : w-A.mulVecLin q∈Y :=
    affineBlock_clock_residue_class C B (F*C₁) A u v block regular clockCap
  have aqV : A.mulVecLin q∈V := by
    have killed := LinearMap.mem_ker.mp
      (affineBlock_regular_coupling_residue C B (F*C₁) A nil comm u v block regular clockCap)
    rw [Matrix.mulVecLin_mul] at killed
    exact LinearMap.mem_ker.mpr killed
  have wV : w∈V := by simpa only [sub_add_cancel] using V.add_mem (square hdiff) aqV
  have wY : w∉Y := by
    intro hy
    have aY : A.mulVecLin q∈Y := by simpa only [sub_sub_cancel] using Y.sub_mem hy hdiff
    have eq0 : (Y.mkQ.comp A.mulVecLin) q=0 := (Submodule.Quotient.mk_eq_zero Y).mpr aY
    exact qNZ (Submodule.disjoint_def.mp injectiveRead _ qD (LinearMap.mem_ker.mpr eq0))
  have wProper (i : J) (x0 : x i=0) : w i=0 := by
    change infinityResidue ((s • rationalRead C v) i)=0
    rw [Pi.smul_apply,rationalRead_diagonal_apply,x0,zero_smul,smul_zero]
    exact infinityResidue_eq_zero_of_below (Or.inl rfl)
  exact block_zero_fiber_onto_of_proper_quotient B x comm w dim wV wY wProper

/-- The actual second supported short block has a primitive
preimage on its own zero-clock fiber for every vector in the
zero-clock kernel. The normalized transfer supplies a nonzero
proper-clock class in the one-dimensional block quotient. -/
theorem ResidualBand.anchored_supported_short_zero_clock_preimage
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
    let J := PhysicalInterval (d+1) p c
    let B := P.primitiveMatrix.submatrix (Subtype.val : J → Fin (d+1)) Subtype.val
    let x := fun j : J => P.x j.val
    ∀ v∈B.mulVecLin.ker, x*v=0 → ∃ w, x*w=0 ∧ B.mulVecLin w=v := by
  classical
  intro T₀ C₀ Y Q D T flat₁ flat₂ paid₁ paid₂ pencil transfer J B x
  let bc := bp.trans pc
  let ac := ab.trans bc
  let aB := a₀.trans_le ab
  let p₀ := aB.trans_le bp
  let M := P.primitiveMatrix
  have read := (P.weak_plateau_detection tri origin top a₀ ab (bc.trans last)
    flat₁ paid₁ le_rfl (ac.trans last)).2.2
  have joint (i : ℕ) (ai : a ≤ i) (_ : i ≤ c) :
      Disjoint (prefixPrimitive M P.W i).ker (prefixErrors P.W i) :=
    P.prefix_primitive_disjoint_of_head_read tri origin ai read
  have errAC := P.prefixErrors_disjoint_restriction_of_head_read tri origin ac read
  have errAB := P.prefixErrors_disjoint_restriction_of_head_read tri origin ab read
  have errBC := P.prefixErrors_disjoint_restriction_of_head_read tri origin bc
    (fun w hw hide => read w hw (fun r hr => hide r ⟨rowPrefix_mono ab hr.1,hr.2⟩))
  have errPC := P.prefixErrors_disjoint_restriction_of_head_read tri origin pc
    (fun w hw hide => read w hw (fun r hr => hide r ⟨rowPrefix_mono (ab.trans bp) hr.1,hr.2⟩))
  have supportB := (P.anchored_supported_block_kernel tri origin top a₀ ab (bc.trans last) flat₁ paid₁).2.2
  have supportC := (P.anchored_supported_block_kernel tri origin top p₀ pc last flat₂ paid₂).2.2
  obtain ⟨square,_,_,dim,comm⟩ :=
    P.anchored_supported_short_column_quotient tri origin top anchor units p₀ pc last g₀ short flat₂ paid₂
  have pMat : (T.map (algebraMap K (RatFunc K)))*U =
      (RatFunc.X : RatFunc K) • ((D.map (algebraMap K (RatFunc K)))*U) := by
    simpa only [map_zero,add_zero] using (rationalPencil_columns_iff_matrix T D 0 U).mp pencil
  have full := physicalPrefix_transfer_rank_retained M tri P.x P.W ac a₀ last joint
    L U G inj unit pMat transfer
  obtain ⟨rows,A,_,_,_,pivot,regU,regG,pen,trans⟩ :=
    physicalPrefix_transfer_regular_gauge M tri P.x P.W ac (joint a le_rfl ac)
      L 1 U G full unit pencil transfer
  have cap := (physicalPrefix_errors_and_proper_clock_cap M tri P.x P.W ac errAC
    L (U*A) (rationalTransferGauge 1 G A) regU regG pen trans).2.2
  obtain ⟨j⟩ : Nonempty β := inferInstance
  let z := fun i => (U*A) i j
  have fixed : z (physicalPrefixInclusion ac (rows j))=1 := by
    have e := congrArg (fun V : Matrix β β (RatFunc K) => V j j) pivot
    simpa only [z,Matrix.submatrix_apply,Function.Embedding.trans_apply,id_eq,Matrix.one_apply_eq] using e
  obtain ⟨headC,peakC,_⟩ := physicalPrefix_supported_two_interval_peak_degrees M tri P.x P.W ab bp pc
    a₀ errAB errBC errPC supportB supportC L z (pen j) (fun i => regU i j)
    ⟨rows j,by rw [fixed]; exact one_ne_zero,by rw [fixed,RatFunc.intDegree_one]⟩ (fun i hi => cap i hi j)
  exact physicalPrefix_short_zero_fiber_of_clock_cap M tri P.x P.W pc p₀ errPC supportC L z
    square dim comm (pen j) headC peakC (fun i hi => cap i hi j)

end RKResearch.Certified.Graded.Chronological
