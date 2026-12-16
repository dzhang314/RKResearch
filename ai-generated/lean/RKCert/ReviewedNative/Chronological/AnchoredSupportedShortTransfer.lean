module

public import RKCert.ReviewedNative.Chronological.AnchoredSupportedClockKernel
public import RKCert.ReviewedNative.Chronological.AnchoredSupportedQuotientGrowth
public import RKCert.ReviewedNative.Chronological.AnchoredTerminalClockCap
public import RKCert.ReviewedNative.Chronological.AnchoredPrefixDetection
public import RKCert.ReviewedNative.Chronological.AnchoredPrefixTransferGauge
public import RKCert.ReviewedNative.Chronological.AnchoredPrefixTransferRank
import RKCert.ReviewedNative.Chronological.AnchoredSupportedMixedGrowth
import RKCert.ReviewedNative.Chronological.RationalBlockGrowth
import Lean.Elab.Tactic.Omega

public section

/-! # The supported short-block quotient bounds the transfer rank -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module Reverse

variable {K : Type*} [Field K]

private theorem matrix_mulVec_mem_ker_of_columns
    {I J β : Type*} [Fintype I] [Fintype β] (D : Matrix J I K) (Z : Matrix I β K)
    (cols : ∀ j, (fun i => Z i j) ∈ D.mulVecLin.ker) (v : β → K) :
    Z.mulVecLin v ∈ D.mulVecLin.ker := by
  have mulZ : D*Z=0 := by
    ext i j
    exact congrFun (LinearMap.mem_ker.mp (cols j)) i
  apply LinearMap.mem_ker.mpr
  change (D.mulVecLin.comp Z.mulVecLin) v=0
  rw [← Matrix.mulVecLin_mul,mulZ,Matrix.mulVecLin_zero,LinearMap.zero_apply]

set_option maxHeartbeats 2900000

/-- Under a one-degree clock cap, a normalized state's head
residue injects by the actual corrected coupling into the block
primitive kernel modulo its image. The dimension bound includes
both the full and short supported cases. -/
private theorem physicalPrefix_rank_le_block_quotient
    {n a b : ℕ} {κ β : Type*} [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β]
    (M : Matrix (Fin n) (Fin n) K) (tri : ∀ i j, i.val<j.val → M i j=0)
    (clk : Fin n → K) (W : Submodule K (Fin n → K)) (ab : a≤b) (a₀ : 0<a)
    (detect : Disjoint (prefixErrors W b) (physicalPrefixRestriction ab).ker)
    (support : ∀ w∈(prefixPrimitive M W b).ker, w ∘ physicalPrefixInclusion ab=0)
    (L : ((PhysicalPrefix n b → K) ⧸ prefixErrors W b) ≃ₗ[K] (κ → K))
    (U : Matrix (PhysicalPrefix n b) β (RatFunc K)) (rows : β ↪ PhysicalPrefix n a)
    (pivot : U.submatrix (rows.trans (physicalPrefixInclusion ab)) id=1)
    (reg : ∀ i : PhysicalPrefix n a, ∀ j, (U (physicalPrefixInclusion ab i) j).intDegree≤0) :
    let J := PhysicalInterval n a b
    let B := M.submatrix (Subtype.val : J → Fin n) Subtype.val
    let y := fun j : J => clk j.val
    let V := B.mulVecLin.ker
    let Y := LinearMap.range B.mulVecLin
    let D := (L.toLinearMap.comp (prefixPrimitive M W b)).toMatrix'
    let T := (L.toLinearMap.comp (prefixClock clk W b)).toMatrix'
    Y≤V → (∀ v, B.mulVecLin (y*v)=y*B.mulVecLin v) →
    (∀ j, (fun i => U i j)∈rationalPencilKernel T D 0) →
    (∀ i : J, ∀ j, (y i • U (physicalIntervalInclusion a₀ i) j).intDegree≤1) →
    Fintype.card β ≤ finrank K (V ⧸ Y.comap V.subtype) := by
  classical
  intro J B y V Y D T square comm pen cap
  let I := PhysicalPrefix n a
  let h := physicalPrefixInclusion (n := n) ab
  let f := physicalIntervalInclusion (n := n) (c := b) a₀
  let C := diagonal y
  let Λ := (Module.finBasis K ((I → K) ⧸ prefixErrors W a)).equivFun
  let T' := (Λ.toLinearMap.comp (prefixClock clk W a)).toMatrix'
  let D' := (Λ.toLinearMap.comp (prefixPrimitive M W a)).toMatrix'
  let B₀ := M.submatrix (Subtype.val : J → Fin n) (Subtype.val : I → Fin n)
  let B₁ : Matrix I I K := M.submatrix Subtype.val Subtype.val
  let C₁ := diagonal (fun i : I => clk i.val)
  obtain ⟨E,into,exactOn,sectionOn⟩ := exists_physicalPrefix_error_lift W ab detect
  let F := E.toMatrix'.submatrix f id
  let A := B₀-F*B₁
  have nil : B*B=0 := by
    apply Matrix.toLin'.injective
    change (B*B).mulVecLin=(0 : Matrix J J K).mulVecLin
    rw [Matrix.mulVecLin_mul,Matrix.mulVecLin_zero]
    exact LinearMap.ext fun v =>
      LinearMap.mem_ker.mp (square (LinearMap.mem_range_self B.mulVecLin v))
  have clock : C.mulVecLin=LinearMap.mulLeft K y := by
    exact LinearMap.ext fun v => funext fun j => Matrix.mulVec_diagonal y v j
  have commute : B*C=C*B := by
    apply Matrix.toLin'.injective
    change (B*C).mulVecLin=(C*B).mulVecLin
    rw [Matrix.mulVecLin_mul,Matrix.mulVecLin_mul,clock]
    exact LinearMap.ext comm
  have chartKer : D'.mulVecLin.ker=(prefixPrimitive M W a).ker := by
    have eq : D'.mulVecLin=Λ.toLinearMap.comp (prefixPrimitive M W a) :=
      LinearMap.ext fun v => LinearMap.toMatrix'_mulVec _ v
    rw [eq,LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr Λ.injective)]
  let Z : Matrix I β K := fun i j => infinityResidue (U (h i) j)
  have residues (j : β) : (fun i => Z i j)∈D'.mulVecLin.ker ∧
      (fun i => Z i j)∈(B*A).mulVecLin.ker := by
    let u := fun i : I => U (h i) j
    let v := fun i : J => U (f i) j
    have ⟨head,block⟩ : u∈rationalPencilKernel T' D' 0 ∧
        rationalRead C v-(RatFunc.X : RatFunc K) • rationalRead B v=
          rationalRead (F*C₁) u+(RatFunc.X : RatFunc K) • rationalRead A u :=
      physicalPrefix_rational_block_equation M tri clk W ab a₀ L Λ E exactOn (fun i => U i j) (pen j)
    exact ⟨rationalPencil_regular_constant_kernel T' D' u (fun i => reg i j) head,
      affineBlock_regular_coupling_residue C B (F*C₁) A nil commute u v block (fun i => reg i j)
        (fun i => by rw [rationalRead_diagonal_apply]; exact cap i j)⟩
  have pivZ : Z.submatrix rows id=1 := by
    ext i j
    have p : U (h (rows i)) j=(1 : Matrix β β (RatFunc K)) i j :=
      congrArg (fun V : Matrix β β (RatFunc K) => V i j) pivot
    change infinityResidue (U (h (rows i)) j)=(1 : Matrix β β K) i j
    rw [p]
    by_cases equal : i=j
    · rw [equal,Matrix.one_apply_eq,Matrix.one_apply_eq]
      simpa only [map_one] using (infinityResidue_const (1:K))
    · rw [Matrix.one_apply_ne equal,Matrix.one_apply_ne equal]
      simpa only [map_zero] using (infinityResidue_const (0:K))
  have left : Function.LeftInverse (fun z : I → K => z ∘ rows) Z.mulVecLin := by
    intro v
    change (Z.submatrix rows id).mulVecLin v=v
    rw [pivZ,Matrix.mulVecLin_one,LinearMap.id_apply]
  have joint : Disjoint (prefixPrimitive M W a).ker (Y.mkQ.comp A.mulVecLin).ker :=
    physicalPrefix_supported_quotient_coupling_detect M tri W ab a₀ E into sectionOn support
  have im (v : β → K) : (A.mulVecLin.comp Z.mulVecLin) v∈V := by
    have ker := LinearMap.mem_ker.mp (matrix_mulVec_mem_ker_of_columns (B*A) Z (fun j => (residues j).2) v)
    rw [Matrix.mulVecLin_mul] at ker
    exact LinearMap.mem_ker.mpr ker
  let S := LinearMap.codRestrict V (A.mulVecLin.comp Z.mulVecLin) im
  let R := (Y.comap V.subtype).mkQ.comp S
  have inj : Function.Injective R := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v vz
    have vo : A.mulVecLin (Z.mulVecLin v)∈Y :=
      (Submodule.Quotient.mk_eq_zero (Y.comap V.subtype)).mp vz
    have vk : Z.mulVecLin v∈(prefixPrimitive M W a).ker := by
      rw [← chartKer]
      exact matrix_mulVec_mem_ker_of_columns D' Z (fun j => (residues j).1) v
    have zi : Z.mulVecLin v=0 :=
      Submodule.disjoint_def.mp joint _ vk (LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero Y).mpr vo))
    exact left.injective (zi.trans (map_zero Z.mulVecLin).symm)
  simpa only [finrank_fintype_fun_eq_card] using LinearMap.finrank_le_finrank_of_injective inj

/-- A proper-clock quadratic cap past a supported block bounds all
literal earlier coordinates by one, even at zero clocks. -/
theorem physicalPrefix_supported_head_degree_le_one
    {n p c : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix (Fin n) (Fin n) K) (tri : ∀ i j, i.val<j.val → M i j=0)
    (clk : Fin n → K) (W : Submodule K (Fin n → K)) (pc : p≤c) (p₀ : 0<p)
    (detect : Disjoint (prefixErrors W c) (physicalPrefixRestriction pc).ker)
    (support : ∀ w∈(prefixPrimitive M W c).ker, w ∘ physicalPrefixInclusion pc=0)
    (L : ((PhysicalPrefix n c → K) ⧸ prefixErrors W c) ≃ₗ[K] (κ → K))
    (z : PhysicalPrefix n c → RatFunc K) :
    let D := (L.toLinearMap.comp (prefixPrimitive M W c)).toMatrix'
    let T := (L.toLinearMap.comp (prefixClock clk W c)).toMatrix'
    z∈rationalPencilKernel T D 0 →
    (∀ i, clk i.val≠0 → (z i).intDegree≤2) →
    ∀ i : PhysicalPrefix n p, (z (physicalPrefixInclusion pc i)).intDegree≤1 := by
  classical
  intro D T pen cap i
  by_contra! large
  let h := physicalPrefixInclusion (n := n) pc
  let f := physicalIntervalInclusion (n := n) (c := c) p₀
  obtain ⟨k,_,maximal⟩ := Finset.exists_max_image Finset.univ
    (fun j : PhysicalPrefix n p => (z (h j)).intDegree) ⟨i,Finset.mem_univ i⟩
  let q := (z (h k)).intDegree
  have largeMax : 1<q := large.trans_le (maximal i (Finset.mem_univ i))
  have kz : z (h k)≠0 := by
    intro z₀
    change 1<(z (h k)).intDegree at largeMax
    rw [z₀,RatFunc.intDegree_zero] at largeMax
    omega
  obtain ⟨j,nz,hj⟩ := physicalPrefix_supported_block_clock_growth M tri clk W pc p₀ L detect support z
    pen q (fun k' => Or.inr (maximal k' (Finset.mem_univ k'))) ⟨k,kz,rfl⟩
  have xNZ : clk j.val≠0 := by
    intro x
    apply nz
    change clk j.val • z (f j)=0
    rw [x,zero_smul]
  have deg := cap (f j) xNZ
  have upper : (clk j.val • z (f j)).intDegree≤2 := by
    rw [RatFunc.smul_eq_C_mul]
    exact rational_intDegree_mul_le_of_nonneg (by decide) (RatFunc.intDegree_C _).le deg
  change q<(clk j.val • z (f j)).intDegree at hj
  omega

/-- Both actual supported intervals spend a degree under the
proper-clock quadratic cap. The first peak is read through the
second head, and the second peak is a proper terminal coordinate
of the same column. -/
theorem physicalPrefix_supported_two_interval_peak_degrees
    {n a b p c : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix (Fin n) (Fin n) K) (tri : ∀ i j, i.val<j.val → M i j=0)
    (clk : Fin n → K) (W : Submodule K (Fin n → K)) (ab : a≤b) (bp : b≤p) (pc : p≤c)
    (a₀ : 0<a)
    (detectAB : Disjoint (prefixErrors W b) (physicalPrefixRestriction ab).ker)
    (detectBC : Disjoint (prefixErrors W c) (physicalPrefixRestriction (bp.trans pc)).ker)
    (detectPC : Disjoint (prefixErrors W c) (physicalPrefixRestriction pc).ker)
    (supportB : ∀ w∈(prefixPrimitive M W b).ker, w ∘ physicalPrefixInclusion ab=0)
    (supportC : ∀ w∈(prefixPrimitive M W c).ker, w ∘ physicalPrefixInclusion pc=0)
    (L : ((PhysicalPrefix n c → K) ⧸ prefixErrors W c) ≃ₗ[K] (κ → K))
    (z : PhysicalPrefix n c → RatFunc K) :
    let D := (L.toLinearMap.comp (prefixPrimitive M W c)).toMatrix'
    let T := (L.toLinearMap.comp (prefixClock clk W c)).toMatrix'
    let ac := ab.trans (bp.trans pc)
    let v := z ∘ physicalPrefixInclusion pc
    z∈rationalPencilKernel T D 0 →
    (∀ i : PhysicalPrefix n a, (z (physicalPrefixInclusion ac i)).intDegree≤0) →
    (∃ i : PhysicalPrefix n a, z (physicalPrefixInclusion ac i)≠0 ∧
      (z (physicalPrefixInclusion ac i)).intDegree=0) →
    (∀ i, clk i.val≠0 → (z i).intDegree≤2) →
    (∀ i, (v i).intDegree≤1) ∧ (∃ i, (v i).intDegree=1) ∧
      ∃ j : PhysicalInterval n p c, clk j.val≠0 ∧
        (z (physicalIntervalInclusion (a₀.trans_le (ab.trans bp)) j)).intDegree=2 := by
  classical
  intro D T ac v pen regular peak cap
  let bc := bp.trans pc
  let aB := a₀.trans_le ab
  let p₀ := aB.trans_le bp
  let zB := z ∘ physicalPrefixInclusion (n := n) bc
  let I := PhysicalPrefix n b
  let Lb := (Module.finBasis K ((I → K) ⧸ prefixErrors W b)).equivFun
  obtain ⟨E,_,exactOn,_⟩ := exists_physicalPrefix_error_lift W bc detectBC
  have penB := (physicalPrefix_rational_block_equation M tri clk W bc aB L Lb E exactOn z pen).1
  have capHead := physicalPrefix_supported_head_degree_le_one M tri clk W pc p₀ detectPC supportC L z pen cap
  obtain ⟨j,_,grow⟩ :=
    physicalPrefix_supported_block_clock_growth M tri clk W ab a₀ Lb detectAB supportB zB
      penB 0 (fun i => Or.inr (regular i)) peak
  obtain ⟨_,live,degree⟩ := rational_clock_growth_live (by decide : (0:ℤ)≤0) grow
  let i := physicalPrefixInclusion bp (physicalIntervalInclusion a₀ j)
  have live₁ : v i≠0 := live
  have peak₁ : (v i).intDegree=1 := by
    change 0<(v i).intDegree at degree
    have upper : (v i).intDegree≤1 := capHead i
    omega
  refine ⟨capHead,⟨i,peak₁⟩,?_⟩
  obtain ⟨k,_,grow⟩ :=
    physicalPrefix_supported_block_clock_growth M tri clk W pc p₀ L detectPC supportC z
      pen 1 (fun i => Or.inr (capHead i)) ⟨i,live₁,peak₁⟩
  obtain ⟨proper,_,degree⟩ := rational_clock_growth_live (by decide : (0:ℤ)≤1) grow
  have upper := cap (physicalIntervalInclusion p₀ k) proper
  refine ⟨k,proper,?_⟩
  omega

/-- An actual normalized transfer over two supported intervals has
rank at most one if the first is short. The second interval may be
short or full. The cap, restriction, same gauge and unit minor are
all fed by the literal earlier coordinates of the given transfer. -/
theorem ResidualBand.anchored_supported_short_transfer_rank_le_one
    {K κ β : Type*} [Field K] [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β]
    {d g a b p c : ℕ} (P : ResidualBand K d g)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid) (anchor : P.x 0=0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0)
    (a₀ : 0<a) (ab : a≤b) (bp : b≤p) (pc : p≤c) (last : c≤d+1)
    (g₀ : 0<g) (short : b-a=2*g-1)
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
      T.map (algebraMap K (RatFunc K)) * U → Fintype.card β≤1 := by
  classical
  intro T₀ C₀ Y Q D T flat₁ flat₂ paid₁ paid₂ pencil transfer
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
  have supportB := (P.anchored_supported_block_kernel tri origin top a₀ ab
    (bc.trans last) flat₁ paid₁).2.2
  have supportC := (P.anchored_supported_block_kernel tri origin top p₀ pc last flat₂ paid₂).2.2
  obtain ⟨square,_,_,dim,comm⟩ :=
    P.anchored_supported_short_column_quotient tri origin top anchor units a₀ ab
      (bc.trans last) g₀ short flat₁ paid₁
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
  let I := PhysicalPrefix (d+1) b
  let Lb := (Module.finBasis K ((I → K) ⧸ prefixErrors P.W b)).equivFun
  let U' : Matrix I β (RatFunc K) := (U*A).submatrix (physicalPrefixInclusion bc) id
  obtain ⟨E,_,exactOn,_⟩ := exists_physicalPrefix_error_lift P.W bc errBC
  have penB (j : β) := (physicalPrefix_rational_block_equation M tri P.x P.W bc aB L Lb E exactOn
    (fun i => (U*A) i j) (pen j)).1
  have capB (i : PhysicalInterval (d+1) a b) (j : β) :
      (P.x i.val • U' (physicalIntervalInclusion a₀ i) j).intDegree≤1 := by
    rw [RatFunc.smul_eq_C_mul]
    have headB : (U' (physicalIntervalInclusion a₀ i) j).intDegree≤1 :=
      physicalPrefix_supported_head_degree_le_one M tri P.x P.W pc p₀ errPC supportC L
        (fun i => (U*A) i j) (pen j) (fun i hi => cap i hi j)
        (physicalPrefixInclusion bp (physicalIntervalInclusion a₀ i))
    exact rational_intDegree_mul_le_of_nonneg (by decide) (RatFunc.intDegree_C _).le headB
  have bound := physicalPrefix_rank_le_block_quotient M tri P.x P.W ab a₀ errAB supportB
    Lb U' rows pivot regU square comm penB capB
  exact bound.trans_eq dim

end RKResearch.Certified.Graded.Chronological
