module

public import RKCert.ReviewedNative.Chronological.AnchoredSecondDeficientGeometry
public import RKCert.ReviewedNative.Chronological.AnchoredPrefixTransferGauge
public import RKCert.ReviewedNative.Chronological.AnchoredPrefixTransferRank
public import RKCert.ReviewedNative.Chronological.RationalProperLeadingMatrix
import RKCert.ReviewedNative.Chronological.AnchoredTerminalBlockGrowth
import RKCert.ReviewedNative.Chronological.RationalTransferReflection
import Lean.Elab.Tactic.Omega

public section

/-! # The first full block makes the second-deficient transfer scalar -/

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix Polynomial Reverse
open scoped Classical

set_option maxHeartbeats 3100000

private theorem quadratic_clock_entry
    {F J β : Type*} [Field F] [Fintype J] [Fintype β]
    (x : J → F) (U : Matrix J β (RatFunc F)) (G : Matrix β β (RatFunc F))
    (law : properQuadraticLeading x U*regularTransferLeading G=
      diagonal (fun i : {i : J // x i≠0} => x i.val)*properQuadraticLeading x U)
    (i : J) (proper : x i≠0) (j : β) :
    (∑ l, infinityResidue (quadraticGrowthScale F*U i l)*regularTransferLeading G l j)=
      x i*infinityResidue (quadraticGrowthScale F*U i j) := by
  let k : {i : J // x i≠0} := ⟨i,proper⟩
  have e := congrArg (fun M : Matrix {i : J // x i≠0} β F => M k j) law
  rw [Matrix.diagonal_mul] at e
  change (∑ l, properQuadraticLeading x U k l*regularTransferLeading G l j)=
    x i*properQuadraticLeading x U k j at e
  simpa only [properQuadraticLeading_apply] using e

/-- Every constant direction of the normalized moving plane reaches
degree two on a proper row of the first full block. The terminal
leading plane is in the primitive kernel, whose restriction there
has dimension at most one. The gauge and exact attained rows are
returned for the scalar profile, not separately chosen. -/
theorem ResidualBand.anchored_second_deficient_normalized_rank_of_two
    {K κ β : Type*} [Field K] [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β]
    {d g a b p c : ℕ} (P : ResidualBand K d g)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 2≤g) (a₀ : 0<a) (ab : a≤b) (bp : b≤p) (pc : p≤c) (last : c≤d+1)
    (wide₁ : b=a+2*g) (wide₂ : c=p+2*(g-1))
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
    g≤rowIngress T₀ 0 a b → rowIngress T₀ 0 p c≤g-1 →
    (∀ j, (fun i => U i j) ∈ rationalPencilKernel T D 0) →
    Q.map (algebraMap K (RatFunc K)) * U.map (parameterShift (1:K)) * G =
      T.map (algebraMap K (RatFunc K)) * U →
    Fintype.card β≤1 ∧
    ∃ (rows : β ↪ PhysicalPrefix (d+1) a) (A : Matrix β β (RatFunc K)),
      let I := PhysicalPrefix (d+1) c
      let bc := bp.trans pc
      let ac := ab.trans bc
      let x := fun i : I => P.x i.val
      let U' := U*A
      let G' := rationalTransferGauge 1 G A
      let V := U'.map (fun f => infinityResidue (quadraticGrowthScale K*f))
      let D' := prefixPrimitive P.primitiveMatrix P.W c
      IsUnit A ∧ U'.submatrix (rows.trans (physicalPrefixInclusion ac)) id=1 ∧
      (∀ i : PhysicalPrefix (d+1) a, ∀ j, (U' (physicalPrefixInclusion ac i) j).intDegree≤0) ∧
      (∀ i j, (G' i j).intDegree≤0) ∧
      (∀ j, (fun i => U' i j) ∈ rationalPencilKernel T D 0) ∧
      Q.map (algebraMap K (RatFunc K)) * U'.map (parameterShift (1:K)) * G' =
        T.map (algebraMap K (RatFunc K)) * U' ∧
      (∀ i j, (U' i j).intDegree≤2) ∧
      (∀ i, x i=0 → U' i∈regularRationalRows K β) ∧
      IsUnit (regularTransferLeading G') ∧
      (∀ v : β → K, v≠0 → ∃ i : PhysicalPrefix (d+1) b, P.x i.val≠0 ∧
        (U'.mulVecLin (algebraMap K (RatFunc K) ∘ v) (physicalPrefixInclusion bc i)).intDegree=2) ∧
      (∀ j, (fun i => V i j)∈D'.ker) ∧
      ∀ i : I, x i≠0 → ∀ j, (∑ k, V i k*regularTransferLeading G' k j)=x i*V i j := by
  classical
  intro T₀ C₀ Y Q D T flat₁ flat₂ paid quota pencil transfer
  let bc := bp.trans pc
  let ac := ab.trans bc
  let aB := a₀.trans_le ab
  let M := P.primitiveMatrix
  let I := PhysicalPrefix (d+1) c
  let Ib := PhysicalPrefix (d+1) b
  let ι := physicalPrefixRestriction (K := K) (n := d+1) bc
  let fb := physicalPrefixInclusion (n := d+1) bc
  let x (i : I) := P.x i.val
  let y (j : Ib) := P.x j.val
  let Db := prefixPrimitive M P.W c
  have read := (P.weak_plateau_detection tri origin top a₀ ab (bc.trans last)
    flat₁ paid le_rfl (ac.trans last)).2.2
  have joint (i : ℕ) (ai : a ≤ i) (_ : i ≤ c) :
      Disjoint (prefixPrimitive M P.W i).ker (prefixErrors P.W i) :=
    P.prefix_primitive_disjoint_of_head_read tri origin ai read
  have errAC := P.prefixErrors_disjoint_restriction_of_head_read tri origin ac read
  have errAB := P.prefixErrors_disjoint_restriction_of_head_read tri origin ab read
  have errBC := P.prefixErrors_disjoint_restriction_of_head_read tri origin bc
    (fun w hw hide => read w hw (fun r hr => hide r ⟨rowPrefix_mono ab hr.1,hr.2⟩))
  have supportB := (P.anchored_supported_block_kernel tri origin top a₀ ab
    (bc.trans last) flat₁ paid).2.2
  obtain ⟨_,_,_,_,_,_,_,projRank,_,_,_⟩ :=
    P.anchored_second_deficient_clock_subspace_of_two anchor origin units top tri large
      a₀ ab bp pc last wide₂ flat₁ flat₂ paid quota
  have pMat : T.map (algebraMap K (RatFunc K))*U =
      (RatFunc.X : RatFunc K) • (D.map (algebraMap K (RatFunc K))*U) := by
    simpa only [map_zero,add_zero] using (rationalPencil_columns_iff_matrix T D 0 U).mp pencil
  have full := physicalPrefix_transfer_rank_retained M tri P.x P.W ac a₀ last joint
    L U G inj unit pMat transfer
  obtain ⟨rows,A,Aunit,_,_,pivot,regU,regG,pen,trans⟩ :=
    physicalPrefix_transfer_regular_gauge M tri P.x P.W ac (joint a le_rfl ac)
      L 1 U G full unit pencil transfer
  let U' := U*A
  let G' := rationalTransferGauge 1 G A
  let V := U'.map (fun f => infinityResidue (quadraticGrowthScale K*f))
  obtain ⟨shift,_,cap⟩ := physicalPrefix_errors_and_proper_clock_cap M tri P.x P.W ac errAC
    L U' G' regU regG pen trans
  let Lb := (Module.finBasis K ((Ib → K) ⧸ prefixErrors P.W b)).equivFun
  let U_b : Matrix Ib β (RatFunc K) := U'.submatrix fb id
  obtain ⟨Err,_,exactOn,_⟩ := exists_physicalPrefix_error_lift P.W bc errBC
  have penB (j : β) := (physicalPrefix_rational_block_equation M tri P.x P.W bc aB L Lb Err exactOn
    (fun i => U' i j) (pen j)).1
  have rkA := (P.weak_plateau_detection tri origin top a₀ ab (bc.trans last) flat₁ paid le_rfl (ac.trans last)).2.1
  have rkB := (P.weak_plateau_detection tri origin top a₀ ab (bc.trans last) flat₁ paid ab (bc.trans last)).2.1
  change rowKappa T₀ C₀ 0 a+g+1=a at rkA
  change rowKappa T₀ C₀ 0 b+g+1=b at rkB
  have dense : rowKappa T₀ C₀ 0 b=rowKappa T₀ C₀ 0 a+2*g := by omega
  have flag := P.anchored_rows (e := 0) tri origin top
  let J := PhysicalInterval (d+1) a b
  obtain ⟨bl,_,comm⟩ := full_block_columns
    (M.submatrix (Subtype.val : J → Fin (d+1)) Subtype.val) (fun j : J => P.x j.val)
    (AnchoredRows.full_block P.x T₀ M flag tri a₀ ab (bc.trans last) flat₁ wide₁ dense)
  have early (v : β → K) (hv : v≠0) : ∃ i : Ib, y i≠0 ∧
      (U_b.mulVecLin (algebraMap K (RatFunc K) ∘ v) i).intDegree=2 := by
    obtain ⟨i,_,proper,deg⟩ := physicalPrefix_full_block_proper_degree_two M tri P.x P.W ab a₀ Lb
      errAB supportB bl comm U_b rows pivot regU (fun i => cap (fb i)) penB v hv
    exact ⟨i,proper,deg⟩
  have shiftB (i : Ib) : rationalRowShift G' (U_b i)-y i • U_b i∈regularRationalRows K β := shift (fb i)
  obtain ⟨injectB,unitLead,_⟩ := proper_quadratic_leading_transfer y U_b G' regG shiftB
    (fun i => cap (fb i)) early
  have peak (v : β → K) (hv : v≠0) : ∃ i : I, x i≠0 ∧
      (U'.mulVecLin (algebraMap K (RatFunc K) ∘ v) i).intDegree=2 := by
    obtain ⟨i,proper,deg⟩ := early v hv
    exact ⟨fb i,proper,deg⟩
  obtain ⟨_,_,clockLead⟩ := proper_quadratic_leading_transfer x U' G' regG shift cap peak
  have zero (i : I) (zero : x i=0) : U' i∈regularRationalRows K β :=
    rational_zeroClock_rows_regular x U' G' regG unitLead shift i zero
  have bound (i : I) (j : β) : (U' i j).intDegree≤2 := by
    by_cases hz : x i=0
    · exact ((mem_regularRationalRows _).mp (zero i hz) j).trans (by decide)
    · exact cap i hz j
  have DK : D.mulVecLin.ker=Db.ker := by
    rw [show D.mulVecLin=L.toLinearMap.comp Db from LinearMap.ext fun v => LinearMap.toMatrix'_mulVec _ v,
      LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr L.injective)]
  have columns (j : β) : (fun i => V i j) ∈ Db.ker := by
    let w (i : I) := quadraticGrowthScale K*U' i j
    have reg (i : I) : (w i).intDegree≤0 :=
      rational_intDegree_mul_le_of_nonneg (by decide : 0≤(-2:ℤ)+2) quadraticGrowthScale_intDegree.le (bound i j)
    have st : w∈rationalPencilKernel T D 0 :=
      (rationalPencilKernel T D 0).smul_mem (quadraticGrowthScale K) (pen j)
    exact DK ▸ rationalPencil_regular_constant_kernel T D w reg st
  have Vker : LinearMap.range V.mulVecLin≤Db.ker := by
    have mulV : D*V=0 := by
      ext i j
      have vj : (fun i => V i j)∈D.mulVecLin.ker := DK.symm ▸ columns j
      exact congrFun (LinearMap.mem_ker.mp vj) i
    rintro _ ⟨v,rfl⟩
    rw [← DK]
    apply LinearMap.mem_ker.mpr
    change (D.mulVecLin.comp V.mulVecLin) v=0
    rw [← Matrix.mulVecLin_mul,mulV,Matrix.mulVecLin_zero,LinearMap.zero_apply]
  have injR : Function.Injective (ι.comp V.mulVecLin) := by
    intro v w eq
    apply injectB
    funext i
    have e := congrFun eq i.val
    change (∑ k, V (fb i.val) k*v k)=(∑ k, V (fb i.val) k*w k) at e
    change (∑ k, properQuadraticLeading y U_b i k*v k)=(∑ k, properQuadraticLeading y U_b i k*w k)
    simp only [properQuadraticLeading_apply]
    exact e
  have maps : LinearMap.range (ι.comp V.mulVecLin)≤Db.ker.map ι := by
    rw [LinearMap.range_comp]
    exact Submodule.map_mono Vker
  have card : Fintype.card β≤1 := by
    have r := LinearMap.finrank_range_of_inj injR
    rw [finrank_fintype_fun_eq_card] at r
    exact r.symm.le.trans ((Submodule.finrank_mono maps).trans projRank)
  refine ⟨card,rows,A,Aunit,pivot,regU,regG,pen,trans,bound,zero,unitLead,early,columns,?_⟩
  intro i proper j
  exact quadratic_clock_entry x U' G' clockLead i proper j

theorem ResidualBand.anchored_second_deficient_normalized_rank
    {K κ β : Type*} [Field K] [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β]
    {d g a b p c : ℕ} (P : ResidualBand K d g)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (a₀ : 0<a) (ab : a≤b) (bp : b≤p) (pc : p≤c) (last : c≤d+1)
    (wide₁ : b=a+2*g) (wide₂ : c=p+2*(g-1))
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
    g≤rowIngress T₀ 0 a b → rowIngress T₀ 0 p c≤g-1 →
    (∀ j, (fun i => U i j) ∈ rationalPencilKernel T D 0) →
    Q.map (algebraMap K (RatFunc K)) * U.map (parameterShift (1:K)) * G =
      T.map (algebraMap K (RatFunc K)) * U →
    Fintype.card β≤1 ∧
    ∃ (rows : β ↪ PhysicalPrefix (d+1) a) (A : Matrix β β (RatFunc K)),
      let I := PhysicalPrefix (d+1) c
      let bc := bp.trans pc
      let ac := ab.trans bc
      let x := fun i : I => P.x i.val
      let U' := U*A
      let G' := rationalTransferGauge 1 G A
      let V := U'.map (fun f => infinityResidue (quadraticGrowthScale K*f))
      let D' := prefixPrimitive P.primitiveMatrix P.W c
      IsUnit A ∧ U'.submatrix (rows.trans (physicalPrefixInclusion ac)) id=1 ∧
      (∀ i : PhysicalPrefix (d+1) a, ∀ j, (U' (physicalPrefixInclusion ac i) j).intDegree≤0) ∧
      (∀ i j, (G' i j).intDegree≤0) ∧
      (∀ j, (fun i => U' i j) ∈ rationalPencilKernel T D 0) ∧
      Q.map (algebraMap K (RatFunc K)) * U'.map (parameterShift (1:K)) * G' =
        T.map (algebraMap K (RatFunc K)) * U' ∧
      (∀ i j, (U' i j).intDegree≤2) ∧
      (∀ i, x i=0 → U' i∈regularRationalRows K β) ∧
      IsUnit (regularTransferLeading G') ∧
      (∀ v : β → K, v≠0 → ∃ i : PhysicalPrefix (d+1) b, P.x i.val≠0 ∧
        (U'.mulVecLin (algebraMap K (RatFunc K) ∘ v) (physicalPrefixInclusion bc i)).intDegree=2) ∧
      (∀ j, (fun i => V i j)∈D'.ker) ∧
      ∀ i : I, x i≠0 → ∀ j, (∑ k, V i k*regularTransferLeading G' k j)=x i*V i j := by
  exact P.anchored_second_deficient_normalized_rank_of_two anchor origin units top tri (by omega)
    a₀ ab bp pc last wide₁ wide₂ L U G inj unit

end RKResearch.Certified.Graded.Chronological
