module

public import RKCert.ReviewedNative.Chronological.AnchoredPostTerminalScalarDegree
import RKCert.ReviewedNative.Chronological.ScalarEndpointProfile
import RKCert.ReviewedNative.Chronological.AnchoredPostTerminalScalarExit
import RKCert.ReviewedNative.Chronological.AnchoredSupportedShortZeroImage
import Lean.Elab.Tactic.Omega

public section

/-! # Actual scalar exit with a debit after the unchanged terminal block -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module Polynomial Reverse

/-- Normalize the entire rational kernel using a single nonzero
final read of the same translated polynomial outer profile. -/
private theorem normalized_shifted_outer_kernel_line
    {K I B R : Type*} [Field K] [Fintype I] [Fintype B] [Fintype R]
    (E : Submodule (RatFunc K) (B → RatFunc K)) (dim : finrank (RatFunc K) E=1)
    (V : Matrix B R (RatFunc K)) (span : LinearMap.range V.mulVecLin=E)
    (endRead : I → B) (p : I → K[X]) (z : R → RatFunc K) (zNZ : z≠0)
    (a : K) (j : I) (jNZ : p j≠0)
    (last : V.submatrix endRead id=
      (vecMulVec (algebraMap K[X] (RatFunc K) ∘ p) z).map (parameterShift a)) :
    let q := fun i => (p i).comp (X+C a)
    ∃ v∈E, (∀ w∈E, ∃ s : RatFunc K, w=s • v) ∧
      ∀ i, v (endRead i)=algebraMap K[X] (RatFunc K) (q i) /
        algebraMap K[X] (RatFunc K) (q j) := by
  classical
  intro q
  obtain ⟨k,kNZ⟩ : ∃ k, z k≠0 := by
    by_contra! no
    exact zNZ (funext no)
  let w : B → RatFunc K := V.col k
  let σ := algebraMap K[X] (RatFunc K)
  let α := parameterShift a (z k)
  have pNZ : q j≠0 := comp_X_add_C_ne_zero_iff.mpr jNZ
  have wE : w∈E := by
    rw [← span]
    refine ⟨Pi.single k 1,?_⟩
    rw [Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
  have read (i : I) : w (endRead i)=α*σ (q i) := by
    have e := congrArg (fun A : Matrix I R (RatFunc K) => A i k) last
    change w (endRead i)=parameterShift a (σ (p i)*z k) at e
    rw [e,map_mul,parameterShift_polynomial,mul_comm]
  have live : w (endRead j)≠0 := by
    rw [read]
    refine mul_ne_zero ?_ (RatFunc.algebraMap_ne_zero pNZ)
    change parameterShift a (z k)≠0
    intro eq
    apply kNZ
    apply (parameterShift a).injective
    rw [eq,map_zero]
  have wNZ : w≠0 := fun eq => live (congrFun eq (endRead j))
  have all : Submodule.span (RatFunc K) ({w} : Set (B → RatFunc K))=E :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr wE)
      (by rw [finrank_span_singleton wNZ,dim])
  have line (y : B → RatFunc K) (hy : y∈E) : ∃ s : RatFunc K, y=s • w := by
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp (all.symm ▸ hy)
    exact ⟨s,hs.symm⟩
  apply normalized_kernel_line_of_final_profile E endRead q j pNZ _ _ ⟨w,wE,live⟩
  · intro y hy v hv eq
    obtain ⟨s,rfl⟩ := line y hy
    obtain ⟨s',rfl⟩ := line v hv
    have e : s*w (endRead j)=s'*w (endRead j) := congrFun eq j
    rw [mul_right_cancel₀ live e]
  · intro y hy
    obtain ⟨s,rfl⟩ := line y hy
    exact ⟨s*α,fun i => by
      change s*w (endRead i)=(s*α)*σ (q i)
      rw [read,mul_assoc]⟩

/-- Pay the dead-space charge with the actual full-clock zero
image. This does not need the old total physical width. -/
private theorem ResidualBand.anchored_full_paid_joint_dead_bound
    {K : Type*} [Field K] {d g a c : ℕ} (P : ResidualBand K d g)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0)
    (top : P.TopPaid) (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (a₀ : 0<a) (ac : a≤c) (cn : c≤d+1) (wide : c=a+2*g) :
    let S := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C₀ ⊓ annih P.W
    rowLevel S Y 0 a=rowLevel S Y 0 c → g≤rowIngress S 0 a c →
    let D := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    2*finrank K (D.ker ⊓ T.ker : Submodule K (PhysicalPrefix (d+1) c → K))≤g := by
  classical
  intro S C₀ Y flat paid D T
  let F := P.anchored_rows (e := 0) tri origin top
  have left := P.weak_plateau_detection tri origin top a₀ ac cn flat paid le_rfl (ac.trans cn)
  have right := P.weak_plateau_detection tri origin top a₀ ac cn flat paid ac cn
  have density : rowKappa S C₀ 0 c=rowKappa S C₀ 0 a+2*g := by
    have lh := left.2.1
    have rh := right.2.1
    change rowKappa S C₀ 0 a+g+1=a at lh
    change rowKappa S C₀ 0 c+g+1=c at rh
    omega
  have ker := (P.anchored_supported_block_kernel tri origin top a₀ ac cn flat paid).1
  have vis := P.prefix_primitive_disjoint_of_head_read tri origin ac left.2.2
  let I := PhysicalInterval (d+1) a c
  let B : Matrix I I K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
  let y := fun i : I => P.x i.val
  obtain ⟨full,_,comm⟩ := full_block_columns B y
    (AnchoredRows.full_block P.x S P.primitiveMatrix F tri a₀ ac cn flat wide density)
  obtain ⟨_,into,_,dim⟩ := physicalPrefix_zero_image_of_block_subspace P.primitiveMatrix tri P.x P.W ac a₀
    (inf_le_left.trans ker.le) ker.ge vis full.ge comm (full_block_zero_fiber_preimage B y full comm)
  have onto : Function.Surjective T :=
    P.prefix_clock_onto anchor origin (fun j => units _ (by omega) (by omega)) c
  let W := prefixErrors P.W c
  have clockDim : finrank K T.ker=finrank K W := by
    have rank := T.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top] at rank
    exact Nat.add_left_cancel (rank.trans W.finrank_quotient_add_finrank.symm)
  exact dim.le.trans ((Submodule.finrank_mono into).trans
    (clockDim.le.trans ((Submodule.finrank_map_le _ P.W).trans P.rank)))

set_option maxHeartbeats 1600000

/-- A shorter first-deficient bank with unchanged terminal cut is impossible in every preceding allocation, under the explicit scalar sample collision policy. -/
theorem ResidualBand.anchored_post_terminal_no_bank
    {K : Type*} [Field K] {d g : ℕ} (P : ResidualBand K d g)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0) (endUnit : ((d+1:ℕ):K)≠0)
    (top : P.TopPaid) (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (width : d+2=2*g*g+5*g) :
    let S := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C₀ ⊓ annih P.W
    let e := rowEnd S Y
    let c := g*g+5*g
    rowIngress S 0 (e (g-1)+1) (e g)<g → e (g+1)=c →
    let I := PhysicalPrefix (d+1) c
    let D := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    let H : Submodule K (I → K) := D.ker ⊓ T.ker
    ((∀ k : ℕ, 0<k → k≤2*d → (k:K)≠0) ∨ 4≤g ∨ 0<finrank K H) → False := by
  classical
  intro S C₀ Y e c short cut I D T H policy
  let h := g*g+3*g
  let W := prefixErrors P.W c
  let t := g-finrank K H
  let L := (Module.finBasis K ((I → K) ⧸ W)).equivFun
  let Q' := L.toLinearMap.comp W.mkQ
  let D' := L.toLinearMap.comp D
  let T' := L.toLinearMap.comp T
  let τ := algebraMap K[X] (RatFunc K)
  obtain ⟨J,ontoJ,split,r,U,_,_,_,_,_,_,_,_,_,_,_,chain,_,_,_,rankChain,
    p,f,j,μ,_,_,μNZ,fNZ,q₂,outer,deg,head,⟨u,bezout⟩,pen,scalar,_⟩ :=
    P.anchored_post_terminal_scalar_degree anchor origin units endUnit top tri large
      width short cut
  let A := shiftedChainPencil (t := t) Q' T' D' J
  let E := (A.map τ).mulVecLin.ker
  obtain ⟨V,span,last⟩ := chain
  have pivotNZ : p j≠0 := by
    intro z
    change 2≤(p j).natDegree at q₂
    rw [z,natDegree_zero] at q₂
    omega
  have final : V.submatrix (fun i : I => (Fin.last t,i)) id=
      (vecMulVec (τ ∘ p) f).map (parameterShift (t:K)) := by
    rw [last,outer]
  obtain ⟨v,vm,line,profile⟩ := normalized_shifted_outer_kernel_line E rankChain V span
    (fun i : I => (Fin.last t,i)) p f fNZ (t:K) j pivotNZ final
  let F := P.anchored_rows (e := 0) tri origin top
  have cn : c≤d+1 := cut ▸ (rowEnd_le (T := S) (Y := Y) (g+1))
  have endRank := P.first_deficient_terminal_rank_of_cut tri origin top cut
  obtain ⟨_,_,_,flat,_,_,_,_,_,_,_,_,_,paid,_⟩ :=
    F.first_deficient_cuts_of_terminal_rank (by omega) endRank short
  have hn : 0<h := by dsimp only [h]; omega
  have hc : h≤c := by dsimp only [h,c]; omega
  have start : e g+1=h :=
    (P.first_deficient_block_of_terminal_rank tri origin top (by omega : 2≤g) short endRank).2.1
  change rowLevel S Y 0 (e g+1)=rowLevel S Y 0 (e (g+1)) at flat
  change rowIngress S 0 (e g+1) (e (g+1))=g at paid
  rw [start,cut] at flat paid
  have wide : c=h+2*g := by dsimp only [h,c]; omega
  have half : 2*finrank K H≤g :=
    P.anchored_full_paid_joint_dead_bound anchor origin units top tri hn hc cn wide flat paid.ge
  exact P.anchored_post_terminal_debit_no_bank_of_scalar_profile anchor origin units top tri
    large width J ontoJ L flat paid.ge half split policy p u j v μ μNZ q₂ deg head bezout pen scalar
    (LinearMap.mem_ker.mp vm) line profile

/-- Exclude the shorter first-deficient bank with unchanged terminal
cut and preceding head error rank g−1. This includes no deletion
and the literal late pivot, with the same scalar collision policy. -/
theorem ResidualBand.anchored_post_terminal_low_head_rank_no_bank
    {K : Type*} [Field K] {d g : ℕ} (P : ResidualBand K d g)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0) (endUnit : ((d+1:ℕ):K)≠0)
    (top : P.TopPaid) (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (width : d+2=2*g*g+5*g) :
    let S := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C₀ ⊓ annih P.W
    let e := rowEnd S Y
    let a := e (g-2)+1
    let c := g*g+5*g
    rowIngress S 0 (e (g-1)+1) (e g)<g → e (g+1)=c →
    finrank K (prefixErrors P.W a)=g-1 →
    let I := PhysicalPrefix (d+1) c
    let D := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    let H : Submodule K (I → K) := D.ker ⊓ T.ker
    ((∀ k : ℕ, 0<k → k≤2*d → (k:K)≠0) ∨ 4≤g ∨ 0<finrank K H) → False := by
  intro S C₀ Y e a c short cut _
  exact P.anchored_post_terminal_no_bank anchor origin units endUnit top tri large width short cut

/-- At the unchanged terminal cut, the shorter first-deficient bank
with one not-yet-visible preceding error is impossible. The same
normalized plane supplies the cofactor's whole-chain generator,
and the actual full terminal block pays the dead-space charge.
The scalar sample collision policy remains explicit. -/
theorem ResidualBand.anchored_post_terminal_no_deletion_no_bank
    {K : Type*} [Field K] {d g : ℕ} (P : ResidualBand K d g)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0) (endUnit : ((d+1:ℕ):K)≠0)
    (top : P.TopPaid) (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (width : d+2=2*g*g+5*g) :
    let S := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C₀ ⊓ annih P.W
    let e := rowEnd S Y
    let b := e (g-1)
    let c := g*g+5*g
    rowIngress S 0 (e (g-1)+1) (e g)<g → e (g+1)=c →
    finrank K (prefixErrors P.W b)=g-1 →
    let I := PhysicalPrefix (d+1) c
    let D := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    let H : Submodule K (I → K) := D.ker ⊓ T.ker
    ((∀ k : ℕ, 0<k → k≤2*d → (k:K)≠0) ∨ 4≤g ∨ 0<finrank K H) → False := by
  intro S C₀ Y e b c short cut rankB I D T H policy
  have rankA := P.anchored_post_terminal_head_rank_if_no_deletion origin top tri (by omega) short cut rankB
  exact P.anchored_post_terminal_low_head_rank_no_bank anchor origin units endUnit top tri large width short cut rankA policy

end RKResearch.Certified.Graded.Chronological
