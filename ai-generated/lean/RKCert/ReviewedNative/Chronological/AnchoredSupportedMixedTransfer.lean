module

public import RKCert.ReviewedNative.Chronological.AnchoredSupportedKernel
public import RKCert.ReviewedNative.Chronological.AnchoredSupportedMixedGrowth
public import RKCert.ReviewedNative.Chronological.AnchoredTerminalClockCap
public import RKCert.ReviewedNative.Chronological.AnchoredPrefixDetection
public import RKCert.ReviewedNative.Chronological.AnchoredPrefixTransferGauge
public import RKCert.ReviewedNative.Chronological.AnchoredPrefixTransferRank
import Lean.Elab.Tactic.Omega

public section

/-! # A moving space cannot traverse the actual mixed supported intervals -/

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix Reverse

private theorem nonzero_column_unit_pivot {F β I J : Type*} [Field F] [DecidableEq β]
    (U : Matrix I β F) (r : β ↪ J) (f : J ↪ I)
    (pivot : U.submatrix (r.trans f) id=1) (j : β) :
    U (f (r j)) j=1 := by
  have eq := congrArg (fun M : Matrix β β F => M j j) pivot
  simpa only [Matrix.submatrix_apply,Function.Embedding.trans_apply,id_eq,Matrix.one_apply_eq] using eq

set_option maxHeartbeats 1900000

/-- Two actual fully paid ingresses, with at least one full
interval, rule out a nonzero invertible rational transfer.
The block boundaries may be separated by a level-entry edge.
There is no extra clock cap or choice of normalization in the
hypotheses; both follow from the same literal earlier head. -/
theorem ResidualBand.anchored_supported_mixed_no_matrix_transfer
    {K κ β : Type*} [Field K] [Fintype κ] [DecidableEq κ]
    [Fintype β] [DecidableEq β] [Nonempty β] {d g a b p c : ℕ}
    (P : ResidualBand K d g)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (a₀ : 0<a) (ab : a≤b) (bp : b≤p) (pc : p≤c) (last : c≤d+1)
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
    (b=a+2*g ∨ c=p+2*g) →
    (∀ j, (fun i => U i j) ∈ rationalPencilKernel T D 0) →
    Q.map (algebraMap K (RatFunc K)) * U.map (parameterShift (1:K)) * G =
      T.map (algebraMap K (RatFunc K)) * U → False := by
  classical
  intro T₀ C₀ Y Q D T flat₁ flat₂ paid₁ paid₂ wide pencil transfer
  let ac := ab.trans (bp.trans pc)
  let p₀ := a₀.trans_le (ab.trans bp)
  let M := P.primitiveMatrix
  let h := P.anchored_rows (e := 0) tri origin top
  have det {i : ℕ} (ai : a ≤ i) (hi : i ≤ d+1) :=
    P.weak_plateau_detection tri origin top a₀ ab ((bp.trans pc).trans last) flat₁ paid₁ ai hi
  have read := (det le_rfl (ac.trans last)).2.2
  have cutRank {i : ℕ} (ai : a ≤ i) (hi : i ≤ d+1) :
      rowKappa T₀ C₀ 0 i + g + 1 = i := (det ai hi).2.1
  have jointly (i : ℕ) (ai : a ≤ i) (_ : i ≤ c) :
      Disjoint (prefixPrimitive M P.W i).ker (prefixErrors P.W i) :=
    P.prefix_primitive_disjoint_of_head_read tri origin ai read
  have errAC := P.prefixErrors_disjoint_restriction_of_head_read tri origin ac read
  have errAB := P.prefixErrors_disjoint_restriction_of_head_read tri origin ab read
  have errBC := P.prefixErrors_disjoint_restriction_of_head_read tri origin (bp.trans pc)
    (fun w hw invisible => read w hw (fun r hr =>
      invisible r ⟨rowPrefix_mono ab hr.1,hr.2⟩))
  have errPC := P.prefixErrors_disjoint_restriction_of_head_read tri origin pc
    (fun w hw invisible => read w hw (fun r hr =>
      invisible r ⟨rowPrefix_mono (ab.trans bp) hr.1,hr.2⟩))
  have supportB := (P.anchored_supported_block_kernel tri origin top a₀ ab
    ((bp.trans pc).trans last) flat₁ paid₁).2.2
  have supportC := (P.anchored_supported_block_kernel tri origin top p₀ pc last flat₂ paid₂).2.2
  let B := M.submatrix (Subtype.val : PhysicalInterval (d+1) a b → Fin (d+1))
    (Subtype.val : PhysicalInterval (d+1) a b → Fin (d+1))
  let B' := M.submatrix (Subtype.val : PhysicalInterval (d+1) p c → Fin (d+1))
    (Subtype.val : PhysicalInterval (d+1) p c → Fin (d+1))
  let y := fun i : PhysicalInterval (d+1) a b => P.x i.val
  let y' := fun i : PhysicalInterval (d+1) p c => P.x i.val
  have fullBlocks : (B.mulVecLin.ker=LinearMap.range B.mulVecLin ∧
      ∀ v, B.mulVecLin (y*v)=y*B.mulVecLin v) ∨
      (B'.mulVecLin.ker=LinearMap.range B'.mulVecLin ∧
        ∀ v, B'.mulVecLin (y'*v)=y'*B'.mulVecLin v) := by
    rcases wide with w | w
    · have rA := cutRank le_rfl (ac.trans last)
      have rB := cutRank ab ((bp.trans pc).trans last)
      have dense : rowKappa T₀ C₀ 0 b=rowKappa T₀ C₀ 0 a+2*g := by omega
      have rows := AnchoredRows.full_block P.x T₀ M h tri a₀ ab
        ((bp.trans pc).trans last) flat₁ w dense
      have cols := full_block_columns B y rows
      exact Or.inl ⟨cols.1,cols.2.2⟩
    · have rP := cutRank (ab.trans bp) (pc.trans last)
      have rC := cutRank ac last
      have dense : rowKappa T₀ C₀ 0 c=rowKappa T₀ C₀ 0 p+2*g := by omega
      have rows := AnchoredRows.full_block P.x T₀ M h tri p₀ pc last flat₂ w dense
      have cols := full_block_columns B' y' rows
      exact Or.inr ⟨cols.1,cols.2.2⟩
  have pMat : (T.map (algebraMap K (RatFunc K)))*U =
      (RatFunc.X : RatFunc K) • ((D.map (algebraMap K (RatFunc K)))*U) := by
    simpa only [map_zero,add_zero] using (rationalPencil_columns_iff_matrix T D 0 U).mp pencil
  have full := physicalPrefix_transfer_rank_retained M tri P.x P.W ac a₀ last jointly
    L U G inj unit pMat transfer
  obtain ⟨rows,A,_,_,_,pivot,regU,regG,pen,trans⟩ :=
    physicalPrefix_transfer_regular_gauge M tri P.x P.W ac (jointly a le_rfl ac)
      L 1 U G full unit pencil transfer
  have cap := (physicalPrefix_errors_and_proper_clock_cap M tri P.x P.W ac errAC
    L (U*A) (rationalTransferGauge 1 G A) regU regG pen trans).2.2
  obtain ⟨j⟩ : Nonempty β := inferInstance
  let z := fun i => (U*A) i j
  have peak : z (physicalPrefixInclusion ac (rows j)) = 1 :=
    nonzero_column_unit_pivot (U*A) rows (physicalPrefixInclusion ac) pivot j
  exact physicalPrefix_supported_mixed_clock_contradiction M tri P.x P.W ab bp pc a₀
    errAB errBC errPC supportB supportC L z fullBlocks (pen j) (fun i => regU i j)
    ⟨rows j,by rw [peak]; exact one_ne_zero,by rw [peak,RatFunc.intDegree_one]⟩ (fun i hi => cap i hi j)

end RKResearch.Certified.Graded.Chronological
