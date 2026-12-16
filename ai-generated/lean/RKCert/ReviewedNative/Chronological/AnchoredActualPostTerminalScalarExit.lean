module

public import RKCert.ReviewedNative.Chronological.AnchoredPostTerminalScalarDegree
import RKCert.ReviewedNative.Chronological.ScalarEndpointProfile
import RKCert.ReviewedNative.Chronological.AnchoredPostTerminalScalarExit
import RKCert.ReviewedNative.Chronological.AnchoredSupportedShortZeroImage
import RKCert.ReviewedNative.Chronological.AnchoredFirstDeficientThreeSlack
import RKCert.ReviewedNative.Chronological.AnchoredLatePivotRegularBlockCollapse
import RKCert.ReviewedNative.Chronological.AnchoredEarlyPivotCancellation
import Lean.Elab.Tactic.Omega

public section

/-! # Actual scalar exit with a debit after the unchanged terminal block -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module Polynomial Reverse

/-- Normalize the entire rational kernel using a single nonzero
final read of the same translated polynomial outer profile. -/
private theorem normalized_shifted_outer_kernel_line
    {K I B R : Type*} [Field K] [Fintype I] [Fintype B] [Fintype R]
    (E : Submodule (RatFunc K) (B → RatFunc K)) (dim : finrank (RatFunc K) E≤1)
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
      (by rwa [finrank_span_singleton wNZ])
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
  obtain ⟨v,vm,line,profile⟩ := normalized_shifted_outer_kernel_line E rankChain.le V span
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

/-- First-deficient earlier terminal cut with both outgoing
primitive charges intact is impossible in all three preceding
allocations. The terminal witness and scalar exit use the same
actual normalized transfer and unchanged collision policy. -/
theorem ResidualBand.anchored_earlier_full_no_bank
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
    let b := e (g-1)
    let h := e g+1
    let c := e (g+1)
    rowIngress S 0 (b+1) (e g)<g → c+1=g*g+5*g →
    rowKappa S C₀ 0 b=rowKappa S C₀ 0 a+2*(g-1) → c=h+2*g →
    let I := PhysicalPrefix (d+1) c
    let D := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    let H : Submodule K (I → K) := D.ker ⊓ T.ker
    ((∀ k : ℕ, 0<k → k≤2*d → (k:K)≠0) ∨ 4≤g ∨ 0<finrank K H) → False := by
  classical
  intro S C₀ Y e a b h c short earlier denseA wideH I D T H policy
  obtain ⟨ab,bm,hc,cn,levelA,flatA,flatH,ia,_,ih,cover,rankW,lowA,mono,capB,_,_,wA,_,_⟩ :=
    P.first_deficient_three_slack_paid_geometry origin top tri large width short
  have a₀ : 0<a := Nat.succ_pos _
  have h₀ : 0<h := Nat.succ_pos _
  have b₀ := a₀.trans_le ab
  have bh : b≤h := ((Nat.le_succ b).trans bm).trans (Nat.le_succ _)
  have bn := bh.trans (hc.trans cn)
  let κ := rowKappa S C₀ 0
  have widthA : b=a+2*(g-1)+(finrank K (prefixErrors P.W b)-finrank K (prefixErrors P.W a)) := by
    change (b-a)+(κ a+2*(g-1)-κ b)=2*(g-1)+
      (finrank K (prefixErrors P.W b)-finrank K (prefixErrors P.W a)) at wA
    change κ b=κ a+2*(g-1) at denseA
    rw [denseA,Nat.sub_self,add_zero] at wA
    omega
  let flag := P.anchored_rows (e := 0) tri origin top
  have mg : g+1≤d := by
    have gg : g≤g*g := by simpa only [Nat.one_mul] using
      Nat.mul_le_mul_right g (by omega : 1≤g)
    omega
  have total : d+2=g*g+g*g+5*g := by rwa [Nat.mul_assoc,Nat.two_mul] at width
  have terminalBudget : c+g*g≤d+2 := by omega
  have jetBudget : c-1+g*g≤d+2 := by omega
  let W := prefixErrors P.W c
  let L := (Module.finBasis K ((I → K) ⧸ W)).equivFun
  let Q' := L.toLinearMap.comp W.mkQ
  let D' := L.toLinearMap.comp D
  let T' := L.toLinearMap.comp T
  let τ := algebraMap K (RatFunc K)
  let ρ := algebraMap K[X] (RatFunc K)
  let t := g-finrank K H
  obtain ⟨J,ontoJ,split,r,U,G,rows,pos,full,unit,_,pivot,regU,regG,pen,trans,chain,
    lower,inject,unit₀,leading,jet⟩ := P.anchored_full_paid_terminal_normalized_clock_jet
      anchor origin units top tri large h₀ hc cn wideH jetBudget flatH ih.ge
  have grade := degree_two_guard_of_three_slack_width large width units endUnit
  have degBound : c-1+g*g-1≤2*g*g+5*g-2 := by
    rw [Nat.mul_assoc,Nat.two_mul]
    omega
  have lower' (v : I → K) (j : Fin r) (nz : ((τ ∘ v) ᵥ* U) j≠0) :
      -(↑(2*g*g+5*g-2) : ℤ)≤(((τ ∘ v) ᵥ* U) j).intDegree :=
    (neg_le_neg (Int.ofNat_le.mpr degBound)).trans (lower v j nz)
  have read := (P.weak_plateau_detection tri origin top h₀ hc cn flatH ih.ge le_rfl
    (hc.trans cn)).2.2
  have detect := P.prefixErrors_disjoint_restriction_of_head_read tri origin hc read
  have denseH : κ c=κ h+2*g := by
    have head := (P.weak_plateau_detection tri origin top h₀ hc cn flatH ih.ge le_rfl
      (hc.trans cn)).2.1
    have last := (P.weak_plateau_detection tri origin top h₀ hc cn flatH ih.ge hc cn).2.1
    change κ h+g+1=h at head
    change κ c+g+1=c at last
    omega
  let BlockH := PhysicalInterval (d+1) h c
  let Bₕ : Matrix BlockH BlockH K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
  obtain ⟨_,_,commH⟩ := full_block_columns Bₕ (fun i => P.x i.val)
    (AnchoredRows.full_block P.x S P.primitiveMatrix flag tri h₀ hc cn flatH wideH denseH)
  obtain ⟨shift,prim,cap⟩ := physicalPrefix_errors_and_proper_clock_cap P.primitiveMatrix
    tri P.x P.W hc detect L U G regU regG pen trans
  let x := fun i : I => P.x i.val
  have matching := proper_clock_first_jet_matching (fun i : {i : I // x i≠0} => x i.val)
    (properQuadraticLeading x U) (properQuadraticFirstJet x U)
    (regularTransferLeading G) (regularTransferFirstJet G) jet
  let : Nonempty (Fin r) := ⟨⟨0,pos⟩⟩
  have witness := physicalPrefix_terminal_clock_error_witness P.primitiveMatrix
    P.x P.W hc commH L U G regU regG trans shift prim cap inject leading matching
  let UB := U.submatrix (physicalPrefixInclusion (bh.trans hc)) id
  have branch :
      (finrank K (prefixErrors P.W b)=g-1 ∧ UB=0) ∨
        (finrank K (prefixErrors P.W b)=g ∧ ∃ w∈P.W, w≠0 ∧
          ∃ l : Fin r → RatFunc K, UB=vecMulVec (τ ∘ (fun i : PhysicalPrefix (d+1) b => w i.val)) l) := by
    by_cases rankA : finrank K (prefixErrors P.W a)=g-1
    · by_cases rankB : finrank K (prefixErrors P.W b)=g-1
      · rw [rankA,rankB,Nat.sub_self,add_zero] at widthA
        let BlockA := PhysicalInterval (d+1) a b
        let Bₐ : Matrix BlockA BlockA K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
        obtain ⟨fullA,dimA,commA⟩ := full_block_columns Bₐ (fun i => P.x i.val)
          (AnchoredRows.full_block_of_quota P.x S P.primitiveMatrix flag tri a₀ ab bn flatA widthA denseA ia.le)
        let Dₐ := prefixPrimitive P.primitiveMatrix P.W b
        let Rₐ := physicalPrefixRestriction (n := d+1) (K := K) ab
        have dimDₐ : finrank K Dₐ.ker=g-1 :=
          (P.anchored_prefix_primitive_duality origin top tri b₀ bn).2.1.trans rankB
        have dimSupp : g-1≤finrank K (Dₐ.ker ⊓ Rₐ.ker : Submodule K (PhysicalPrefix (d+1) b → K)) :=
          dimA.ge.trans (physicalPrefix_block_kernel_finrank_le_supported P.primitiveMatrix tri P.W ab a₀)
        have support : Dₐ.ker≤Rₐ.ker :=
          (Submodule.eq_of_le_of_finrank_le inf_le_left (dimDₐ.trans_le dimSupp)).ge.trans inf_le_right
        have zeroB := P.no_deletion_regular_block_collapses_of_supported_prefix
          tri a₀ ab bh hc (rankA.trans rankB.symm) support grade fullA commA L U G regU regG unit
          pen trans lower' inject unit₀ leading jet
        exact Or.inl ⟨rankB,zeroB⟩
      · have rankB' : finrank K (prefixErrors P.W b)=g := by
          change finrank K (prefixErrors P.W a)≤finrank K (prefixErrors P.W b) at mono
          change finrank K (prefixErrors P.W b)≤g at capB
          omega
        have wideA : b=a+2*(g-1)+1 := by rw [rankA,rankB',show g-(g-1)=1 by omega] at widthA; exact widthA
        have same := (P.preceding_invisible_line_of_paid_prefixes (by omega) ab cover levelA flatA rankW).1
        obtain ⟨w,hw,invis,head,live⟩ :=
          P.preceding_supported_invisible_of_paid_ranks origin (by omega) rankW rankA rankB' same
        let Block := PhysicalInterval (d+1) a b
        obtain ⟨j,hj⟩ : ∃ j : Block, w j.val≠0 := by
          by_contra! no
          exact live (funext no)
        let p := physicalIntervalInclusion (n := d+1) (c := b) a₀ j
        have hp : w p.val≠0 := hj
        have wNZ : w≠0 := fun z => hp (congrFun z p.val)
        have oldHead (i : PhysicalPrefix (d+1) a) : w i.val=0 := head i.val i.property.2
        have kept := P.late_pivot_kept_block_of_shortening origin ab a₀ w hw p oldHead hp
          (P.preceding_shortening_rows_of_paid_width origin top tri a₀ ab bn w
            flatA wideA denseA ia.le cover hw invis)
        obtain ⟨_,line⟩ :=
          P.late_pivot_regular_block_collapses_of_kept origin top tri (by omega) a₀ ab bh hc bn grade
            w hw p rankA rankB' invis oldHead hp kept L U G regU regG unit pen trans lower'
            inject unit₀ leading jet
        exact Or.inr ⟨rankB',w,hw,wNZ,_,line⟩
    · have rankA' : finrank K (prefixErrors P.W a)=g := by
        change g-1≤finrank K (prefixErrors P.W a) at lowA
        change finrank K (prefixErrors P.W a)≤finrank K (prefixErrors P.W b) at mono
        change finrank K (prefixErrors P.W b)≤g at capB
        omega
      have rankB : finrank K (prefixErrors P.W b)=g := by
        change finrank K (prefixErrors P.W a)≤finrank K (prefixErrors P.W b) at mono
        change finrank K (prefixErrors P.W b)≤g at capB
        omega
      rw [rankA',rankB,Nat.sub_self,add_zero] at widthA
      let Z := P.W ⊓ annih (rowGraph S 0 b)
      have dimZ : finrank K Z=1 :=
        (P.preceding_invisible_line_of_paid_prefixes (by omega) ab cover levelA flatA rankW).2
      obtain ⟨w,hwZ,wNZ⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp dimZ.ge)
      let A := PhysicalPrefix (d+1) a
      let R : (Fin (d+1) → K) →ₗ[K] (A → K) := LinearMap.funLeft K K Subtype.val
      let F := R.domRestrict P.W
      have dimF := F.finrank_range_add_finrank_ker
      rw [show F=R.domRestrict P.W from rfl,LinearMap.range_domRestrict] at dimF
      change finrank K (prefixErrors P.W a)+finrank K F.ker=finrank K P.W at dimF
      rw [rankA',rankW] at dimF
      have dw : finrank K F.ker=0 := Nat.add_left_cancel (dimF.trans (Nat.add_zero g).symm)
      obtain ⟨p,pNZ⟩ : ∃ p : A, w p.val≠0 := by
        by_contra! none
        have mem : (⟨w,hwZ.1⟩ : P.W)∈F.ker := LinearMap.mem_ker.mpr (funext none)
        rw [Submodule.finrank_eq_zero.mp dw] at mem
        exact wNZ (congrArg Subtype.val ((Submodule.mem_bot _).mp mem))
      have rowData := P.preceding_row_image_of_paid_width origin top tri a₀ ab bn flatA widthA denseA ia.le
      obtain ⟨ξ,z,_,eig,err,live⟩ := witness
      obtain ⟨_,_,line⟩ :=
        P.early_pivot_regular_block_collapses_of_paid_rows origin top tri (by omega) a₀ ab bh hc bn
          grade w hwZ.1 p rankW rankA' rankB hwZ.2 pNZ rowData L U G regU regG unit
          pen trans lower' ⟨ξ,z,eig,err,live⟩ inject unit₀ leading jet
      exact Or.inr ⟨rankB,w,hwZ.1,wNZ,_,line⟩
  have penCol : T'.toMatrix'.map τ*U=(RatFunc.X : RatFunc K) • (D'.toMatrix'.map τ*U) := by
    simpa only [map_zero,add_zero] using
      (rationalPencil_columns_iff_matrix T'.toMatrix' D'.toMatrix' 0 U).mp pen
  obtain ⟨sep,F,Fh,rankF,_,w,hw,pivotF,p0,lineF,eigen,⟨wX,hwX,xEq⟩,primF⟩ :=
    P.paid_terminal_first_visible_line_of_preceding origin top tri (by omega)
      b₀ bh hc cn L U G unit flatH ih.ge regU regG penCol trans branch witness
  obtain ⟨one,p,f,_,_,_,_,_,_,μ,ε,_,_,fNZ,μNZ,outer,_,_,_,⟨u,bezout⟩,scalar⟩ :=
    P.paid_terminal_polynomial_profile_of_visible_line tri Fh hc L U G unit pos full
      sep rankF w wX hw hwX pivotF p0 regU regG penCol trans lineF eigen xEq primF
  obtain ⟨j,_,_,q₂,deg,head,penP,cleared,_⟩ :=
    P.paid_full_terminal_scalar_degree_of_outer_profile origin top tri h₀ hc cn wideH
      L U G rows p f μ ε flatH ih.ge pivot regU regG pen trans fNZ μNZ outer scalar
  let A := shiftedChainPencil (t := t) Q' T' D' J
  let E := (A.map ρ).mulVecLin.ker
  obtain ⟨V,span,last⟩ := chain
  have dim : finrank (RatFunc K) E≤1 := by
    have upper := V.mulVecLin.finrank_range_le
    rw [finrank_fintype_fun_eq_card,Fintype.card_fin] at upper
    rw [show LinearMap.range V.mulVecLin=E from span] at upper
    exact upper.trans one.le
  have pivotNZ : p j≠0 := by
    intro z
    change 2≤(p j).natDegree at q₂
    rw [z,natDegree_zero] at q₂
    omega
  have final : V.submatrix (fun i : I => (Fin.last t,i)) id=
      (vecMulVec (ρ ∘ p) f).map (parameterShift (t:K)) := by
    rw [last,outer]
  obtain ⟨v,vm,line,profile⟩ := normalized_shifted_outer_kernel_line E dim V span
    (fun i : I => (Fin.last t,i)) p f fNZ (t:K) j pivotNZ final
  have half : 2*finrank K H≤g :=
    P.anchored_full_paid_joint_dead_bound anchor origin units top tri h₀ hc cn wideH flatH ih.ge
  exact P.anchored_paid_terminal_no_bank_of_scalar_profile anchor origin units top tri
    large h₀ hc cn mg terminalBudget J ontoJ L flatH ih.ge half split policy p u j v μ μNZ q₂ deg
    head bezout penP cleared (LinearMap.mem_ker.mp vm) line profile

/-- At the earlier terminal cut, fully paid preceding and
terminal blocks are impossible if the preceding head sees g−1
errors. This covers both no deletion and the literal late pivot,
with the same normalized plane and paid scalar suffix. -/
theorem ResidualBand.anchored_earlier_full_low_head_rank_no_bank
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
    let b := e (g-1)
    let h := e g+1
    let c := e (g+1)
    rowIngress S 0 (b+1) (e g)<g → c+1=g*g+5*g →
    rowKappa S C₀ 0 b=rowKappa S C₀ 0 a+2*(g-1) → c=h+2*g →
    finrank K (prefixErrors P.W a)=g-1 →
    let I := PhysicalPrefix (d+1) c
    let D := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    let H : Submodule K (I → K) := D.ker ⊓ T.ker
    ((∀ k : ℕ, 0<k → k≤2*d → (k:K)≠0) ∨ 4≤g ∨ 0<finrank K H) → False := by
  intro S C₀ Y e a b h c short earlier denseA wideH _
  exact P.anchored_earlier_full_no_bank anchor origin units endUnit top tri large width short earlier denseA wideH

/-- At the earlier terminal cut, a shorter first-deficient bank
with two full outgoing blocks and no preceding deletion is
impossible. The actual cuts and the same gauge feed the existing
paid scalar suffix. The collision policy is still explicit. -/
theorem ResidualBand.anchored_earlier_full_no_deletion_no_bank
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
    let b := e (g-1)
    let h := e g+1
    let c := e (g+1)
    rowIngress S 0 (b+1) (e g)<g → c+1=g*g+5*g →
    b=a+2*(g-1) → c=h+2*g → finrank K (prefixErrors P.W b)=g-1 →
    let I := PhysicalPrefix (d+1) c
    let D := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    let H : Submodule K (I → K) := D.ker ⊓ T.ker
    ((∀ k : ℕ, 0<k → k≤2*d → (k:K)≠0) ∨ 4≤g ∨ 0<finrank K H) → False := by
  classical
  intro S C₀ Y e a b h c short earlier wideA wideH rankB I D T H policy
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,low,mono,_,κA,_,wA,_,_⟩ :=
    P.first_deficient_three_slack_paid_geometry origin top tri large width short
  have rankA : finrank K (prefixErrors P.W a)=g-1 := by
    change g-1≤finrank K (prefixErrors P.W a) at low
    change finrank K (prefixErrors P.W a)≤finrank K (prefixErrors P.W b) at mono
    omega
  let κ := rowKappa S C₀ 0
  have denseA : κ b=κ a+2*(g-1) := by
    have eq := wA
    change (b-a)+(κ a+2*(g-1)-κ b)=2*(g-1)+
      (finrank K (prefixErrors P.W b)-finrank K (prefixErrors P.W a)) at eq
    change κ b+(κ a+2*(g-1)-κ b)=κ a+2*(g-1) at κA
    rw [rankA,rankB,Nat.sub_self,add_zero] at eq
    omega
  exact P.anchored_earlier_full_low_head_rank_no_bank anchor origin units endUnit top tri
    large width short earlier denseA wideH rankA policy

end RKResearch.Certified.Graded.Chronological
