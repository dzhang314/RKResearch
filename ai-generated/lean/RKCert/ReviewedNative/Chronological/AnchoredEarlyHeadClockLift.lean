module

public import RKCert.ReviewedNative.Chronological.AnchoredPrecedingPrimitiveHeadLine
public import RKCert.ReviewedNative.Chronological.AnchoredTerminalClockErrorResidue
public import RKCert.ReviewedNative.Chronological.RationalRegularResidueRead
import RKCert.ReviewedNative.Chronological.ProperClockEigenPairing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

public section

/-! # The full-error early pivot has an actual head clock lift -/

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix Reverse

variable {K : Type*} [Field K]

set_option maxHeartbeats 1100000

private theorem exists_clock_eigenvector {I β : Type*} [Fintype I] [Fintype β] [Nonempty β]
    (x : I → K) (V : Matrix I β K) (G : Matrix β β K)
    (inj : Function.Injective V.mulVecLin)
    (law : ∀ i j, (V*G) i j=x i*V i j) :
    ∃ (ξ : K) (z : β → K), z≠0 ∧ G *ᵥ z=ξ • z := by
  classical
  let j := Classical.choice (inferInstance : Nonempty β)
  let u := (Pi.single j (1:K) : β → K)
  have u0 : u≠0 := by
    intro zero
    have q := congrFun zero j
    change (Pi.single j (1:K) : β → K) j=0 at q
    rw [Pi.single_eq_same] at q
    exact one_ne_zero q
  obtain ⟨i,hi⟩ : ∃ i, (V *ᵥ u) i≠0 := by
    by_contra! all
    exact u0 (inj ((funext all).trans (map_zero V.mulVecLin).symm))
  have row0 : V i≠0 := by
    intro h
    exact hi (by change V i ⬝ᵥ u=0; rw [h,zero_dotProduct])
  have left : V i ᵥ* G=x i • V i := funext (law i)
  obtain ⟨z,ze,zn⟩ := (proper_clock_left_eigen_pairing x V G inj law (x i) (V i) left).2 row0
  exact ⟨x i,z,fun q => zn (by rw [q,map_zero]),ze⟩

/-- In the equal-error, full-visible preceding allocation, the
first-jet-normalized terminal transfer supplies the head clock
lift for its actual preceding invisible error. It also certifies
that the deleted pivot's constant row is live. No lift or live
residue is assumed separately. -/
theorem ResidualBand.first_deficient_early_head_clock_lift
    {κ β : Type*} [Fintype κ] [DecidableEq κ] [Fintype β] [Nonempty β]
    {d g : ℕ} (P : ResidualBand K d g)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (near : 2*g*g+5*g≤d+1)
    (a b : ℕ) (ab : a≤b)
    (w : Fin (d+1) → K) (hw : w∈P.W) (p : PhysicalPrefix (d+1) a) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T₀ (C₀ ⊓ annih P.W)
    let h := g*g+3*g
    let c := g*g+5*g
    let hc : h≤c := by dsimp only [h,c]; omega
    let I := PhysicalPrefix (d+1) c
    let x := fun i : I => P.x i.val
    a=e (g-2)+1 →
    b=e (g-1) →
    rowIngress T₀ 0 (e (g-1)+1) (e g)<g →
    finrank K (prefixErrors P.W a)=g →
    finrank K (prefixErrors P.W b)=g →
    w∈annih (rowGraph T₀ 0 b) →
    w p.val≠0 →
    ∀ (L : ((I → K) ⧸ prefixErrors P.W c) ≃ₗ[K] (κ → K))
      (U : Matrix I β (RatFunc K)) (G : Matrix β β (RatFunc K)),
    let Q := (L.toLinearMap.comp (prefixErrors P.W c).mkQ).toMatrix'
    let D := (L.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W c)).toMatrix'
    let T := (L.toLinearMap.comp (prefixClock P.x P.W c)).toMatrix'
    (∀ i : PhysicalPrefix (d+1) h, ∀ j, (U (physicalPrefixInclusion hc i) j).intDegree≤0) →
    (∀ i j, (G i j).intDegree≤0) →
    (∀ j, (fun i => U i j)∈rationalPencilKernel T D 0) →
    Q.map (algebraMap K (RatFunc K)) * U.map (parameterShift (1:K))*G=
      T.map (algebraMap K (RatFunc K))*U →
    (∀ i, rationalRowShift G (U i)-x i • U i∈regularRationalRows K β) →
    (∀ i, (RatFunc.X : RatFunc K)⁻¹ • (x i • U i)-
      ∑ k, P.primitiveMatrix i.val k.val • U k∈regularRationalRows K β) →
    (∀ i, x i≠0 → ∀ j, (U i j).intDegree≤2) →
    let V₂ := properQuadraticLeading x U
    let G₀ := regularTransferLeading G
    let G₁ := regularTransferFirstJet G
    Function.Injective V₂.mulVecLin →
    (∀ i j, (V₂*G₀) i j=x i.val*V₂ i j) →
    (∀ (ξ : K) (z : β → K), G₀ *ᵥ z=ξ • z →
      ∀ i, x i.val=ξ → (V₂ *ᵥ (G₁ *ᵥ z)) i=-(2*ξ)*(V₂ *ᵥ z) i) →
    (∃ wX∈P.W, ∀ i : PhysicalPrefix (d+1) a, P.x i.val*w i.val=wX i.val) ∧
    ∃ ac : a≤c, (fun j => infinityResidue (U (physicalPrefixInclusion ac p) j))≠0 := by
  classical
  intro T₀ C₀ e h c hc I x ha hb short rankA rankB invis wp L U G Q D T regHead regG pen tr
    shift prim cap V₂ G₀ G₁ inj law matching
  have lg : 2≤g := by omega
  have ehead := (P.first_deficient_block tri origin top lg near short).2.1
  change e g+1=h at ehead
  have bh : b≤h := by
    rw [hb,← ehead]
    exact (rowEnd_mono (T := T₀) (Y := C₀ ⊓ annih P.W) (Nat.sub_le g 1)).trans (Nat.le_succ _)
  let bc := bh.trans hc
  let ac := ab.trans bc
  let A := PhysicalPrefix (d+1) a
  let B := PhysicalPrefix (d+1) b
  let iA := physicalPrefixInclusion (n := d+1) ac
  let iB := physicalPrefixInclusion (n := d+1) bc
  let rb := physicalPrefixRestriction (K := K) (n := d+1) ab
  let wA : A → K := fun i => w i.val
  have wa0 : wA≠0 := fun eq => wp (congrFun eq p)
  have headLine := P.first_deficient_preceding_primitive_head_line origin top tri large near a b ab w hw
    ha hb short rankA rankB invis wa0
  obtain ⟨ξ,z,zn,eig⟩ := exists_clock_eigenvector (fun i : {i : I // x i≠0} => x i.val) V₂ G₀ inj law
  let E : I → β → K := fun i j => infinityResidue ((rationalRowShift G (U i)-x i • U i) j)
  let eC : I → K := fun i => E i ⬝ᵥ z
  have notZero : eC≠0 := by
    obtain ⟨i,_,_,seen⟩ :=
      P.first_deficient_terminal_clock_error_detects_eigen origin top tri large near short U G regHead regG
        shift prim cap inj law matching ξ z zn eig
    exact fun q => seen (congrFun q i)
  have qClk := (physicalPrefix_reads_as_products P.primitiveMatrix P.x P.W L).2
  change Q*diagonal x=T at qClk
  have readError (j : β) :
      rationalRead Q (fun i => (rationalRowShift G (U i)-x i • U i) j)=0 := by
    have right : (fun i => (x i • U i) j)=rationalRead (diagonal x) (fun i => U i j) :=
      funext fun i => (rationalRead_diagonal_apply x (fun i => U i j) i).symm
    change rationalRead Q ((fun i => rationalRowShift G (U i) j)-(fun i => (x i • U i) j))=0
    rw [map_sub,right,← LinearMap.comp_apply,← rationalRead_mul,qClk]
    apply sub_eq_zero.mpr
    funext i
    change (Q.map (algebraMap K (RatFunc K))*(U.map (parameterShift (1:K))*G)) i j=
      (T.map (algebraMap K (RatFunc K))*U) i j
    rw [← Matrix.mul_assoc,tr]
  have errCol (j : β) : (fun i => E i j)∈prefixErrors P.W c := by
    let v : I → RatFunc K := fun i => (rationalRowShift G (U i)-x i • U i) j
    have rv (i : I) : (v i).intDegree≤0 := (mem_regularRationalRows _).mp (shift i) j
    apply (Submodule.Quotient.mk_eq_zero _).mp
    apply L.injective
    rw [map_zero]
    change (L.toLinearMap.comp (prefixErrors P.W c).mkQ) (infinityResidue ∘ v)=0
    rw [← LinearMap.toMatrix'_mulVec]
    change Q.mulVecLin (infinityResidue ∘ v)=0
    funext i
    rw [← (rationalRead_regular_residue Q v rv i).2,readError j,Pi.zero_apply,
      infinityResidue_eq_zero_of_below (Or.inl rfl : rationalGrowthBelow (0 : RatFunc K) 0)]
    rfl
  have err : eC∈prefixErrors P.W c := by
    have eq : eC=∑ j : β, z j • (fun i => E i j) := by
      funext i
      change (∑ j, E i j*z j)=(∑ j : β, z j • (fun k => E k j)) i
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
    rw [eq]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (errCol j))
  obtain ⟨w0,hw0,err0⟩ := err
  change (fun i : I => w0 i.val)=eC at err0
  have errHead : (fun i : A => eC (iA i))≠0 := by
    intro zero
    have rankW : finrank K P.W=g := (P.first_deficient_block tri origin top lg near short).1
    let RR : (Fin (d+1) → K) →ₗ[K] (A → K) :=
      LinearMap.funLeft K K (Subtype.val : PhysicalPrefix (d+1) a → Fin (d+1))
    let r := RR.domRestrict P.W
    have sum := r.finrank_range_add_finrank_ker
    rw [show r=RR.domRestrict P.W from rfl,LinearMap.range_domRestrict] at sum
    change finrank K (prefixErrors P.W a)+finrank K r.ker=finrank K P.W at sum
    rw [rankA,rankW] at sum
    have rk0 : finrank K r.ker=0 := Nat.add_left_cancel (sum.trans (Nat.add_zero g).symm)
    have rw0 : (⟨w0,hw0⟩ : P.W)∈r.ker := by
      apply LinearMap.mem_ker.mpr
      funext i
      have eq := congrFun err0 (iA i)
      have wh := congrFun zero i
      exact eq.trans wh
    rw [Submodule.finrank_eq_zero.mp rk0] at rw0
    have z0 : w0=0 := congrArg Subtype.val ((Submodule.mem_bot _).mp rw0)
    rw [z0] at err0
    exact notZero err0.symm
  let LB := (Module.finBasis K ((B → K) ⧸ prefixErrors P.W b)).equivFun
  let DB := (LB.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W b)).toMatrix'
  let TB := (LB.toLinearMap.comp (prefixClock P.x P.W b)).toMatrix'
  let Pcb := (physicalPrefixRestriction (K := K) (n := d+1) bc).toMatrix'
  let Jcb := ((LB.toLinearMap.comp (prefixQuotientRestriction P.W bc)).comp L.symm.toLinearMap).toMatrix'
  have ⟨_,dComm,tComm⟩ : _ ∧ DB*Pcb=Jcb*D ∧ TB*Pcb=Jcb*T :=
    prefixReads_restrict_matrix P.primitiveMatrix tri P.x P.W bc L LB
  let u : B → β → K := fun i j => infinityResidue (U (iB i) j)
  let uB : B → K := fun i => u i ⬝ᵥ z
  let uA : A → K := fun i => uB (physicalPrefixInclusion ab i)
  have colB (j : β) : (fun i => u i j)∈(prefixPrimitive P.primitiveMatrix P.W b).ker := by
    let v : I → RatFunc K := fun i => U i j
    let vB : B → RatFunc K := v ∘ iB
    have ev : rationalRead Pcb v=vB := physicalPrefixRestriction_rationalRead bc v
    have eq : rationalRead T v=(RatFunc.X : RatFunc K) • rationalRead D v := by
      simpa only [map_zero,add_zero] using (mem_rationalPencilKernel T D 0 v).mp (pen j)
    have lift := congrArg (rationalRead Jcb) eq
    rw [map_smul,← LinearMap.comp_apply,← rationalRead_mul,← tComm,rationalRead_mul,
      LinearMap.comp_apply,ev,← LinearMap.comp_apply,← rationalRead_mul,← dComm,
      rationalRead_mul,LinearMap.comp_apply,ev] at lift
    have penB : vB∈rationalPencilKernel TB DB 0 :=
      (mem_rationalPencilKernel TB DB 0 vB).mpr (by simpa only [map_zero,add_zero] using lift)
    have regB (i : B) : (vB i).intDegree≤0 :=
      regHead (physicalPrefixInclusion bh i) j
    have ker := LinearMap.mem_ker.mp (rationalPencil_regular_constant_kernel TB DB vB regB penB)
    apply LinearMap.mem_ker.mpr
    apply LB.injective
    rw [map_zero]
    exact (LinearMap.toMatrix'_mulVec (LB.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W b))
      (infinityResidue ∘ vB)).symm.trans ker
  have kerB : uB∈(prefixPrimitive P.primitiveMatrix P.W b).ker := by
    have eq : uB=∑ j : β, z j • (fun i => u i j) := by
      funext i
      change (∑ j, u i j*z j)=(∑ j : β, z j • (fun k => u k j)) i
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
    rw [eq]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (colB j))
  have line : uA∈K ∙ wA := headLine ▸ (show uA∈(prefixPrimitive P.primitiveMatrix P.W b).ker.map rb
    from ⟨uB,kerB,rfl⟩)
  obtain ⟨q,qeq⟩ := Submodule.mem_span_singleton.mp line
  have resHead (i : A) : eC (iA i)=ξ*uA i-P.x i.val*uA i := by
    have eq := rationalRowShift_regular_constant G regG (U (iA i))
      (fun j => regHead (physicalPrefixInclusion (ab.trans bh) i) j) (P.x i.val)
    change E (iA i)=_ at eq
    change E (iA i) ⬝ᵥ z=_
    rw [eq,sub_dotProduct,← Matrix.dotProduct_mulVec,eig,dotProduct_smul,smul_dotProduct,smul_eq_mul,smul_eq_mul]
    rfl
  have q0 : q≠0 := by
    intro zero
    rw [zero,zero_smul] at qeq
    apply errHead
    funext i
    rw [resHead,← qeq,Pi.zero_apply,mul_zero,mul_zero,sub_zero]
  let wX := ξ • w-q⁻¹ • w0
  refine ⟨⟨wX,P.W.sub_mem (P.W.smul_mem _ hw) (P.W.smul_mem _ hw0),?_⟩,ac,?_⟩
  · intro i
    have value := congrFun err0 (iA i)
    change w0 i.val=eC (iA i) at value
    have scale : uA i=q*w i.val := (congrFun qeq i).symm
    change P.x i.val*w i.val=ξ*w i.val-q⁻¹*w0 i.val
    rw [value,resHead,scale]
    field_simp [q0]
    ring
  · intro zero
    have unseen : uA p=0 := by
      change ((fun j => infinityResidue (U (iA p) j)) ⬝ᵥ z)=0
      rw [zero,zero_dotProduct]
    have scale : uA p=q*w p.val := (congrFun qeq p).symm
    exact (mul_ne_zero q0 wp) (scale.symm.trans unseen)

end RKResearch.Certified.Graded.Chronological
