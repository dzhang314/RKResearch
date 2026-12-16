module

public import RKCert.ReviewedNative.Chronological.AnchoredPaidTerminalJet
public import RKCert.ReviewedNative.Chronological.AnchoredNoDeletionRegularBlockCollapse
public import RKCert.ReviewedNative.Chronological.AnchoredTerminalClockErrorResidue
public import RKCert.ReviewedNative.Chronological.AnchoredFirstVisiblePrefixSelection
import RKCert.ReviewedNative.Chronological.AnchoredLatePivotRegularBlockCollapse
import RKCert.ReviewedNative.Chronological.AnchoredEarlyPivotCancellation
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

public section

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module Polynomial Reverse

set_option maxHeartbeats 1500000

/-- The same signed-grade factor is paid throughout the shorter
bank; the outer endpoint factors into two already paid casts. -/
theorem degree_two_guard_of_three_slack_width
    {K : Type*} [Field K] {d g : ℕ} (large : 3≤g) (width : d+2=2*g*g+5*g)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0) (endUnit : ((d+1:ℕ):K)≠0)
    (k : ℤ) (lo : -(↑(2*g*g+5*g-2) : ℤ)≤k) (hi : k≤0) : (k:K)-2≠0 := by
  have factored : d+1+1=g*(2*g+5) := by
    calc
      _ = d+2 := rfl
      _ = 2*g*g+5*g := width
      _ = _ := by ring
  have gd : g≤d := by
    have gg : g≤g*g := by simpa only [Nat.one_mul] using
      Nat.mul_le_mul_right g (by omega : 1≤g)
    omega
  have hd : 2*g+5≤d := by
    have gg : 0<g*g := Nat.mul_pos (by omega) (by omega)
    omega
  have outer : ((d+1+1:ℕ):K)≠0 := by
    rw [factored,Nat.cast_mul]
    exact mul_ne_zero (units g (by omega) gd) (units (2*g+5) (by omega) hd)
  have mid (n : ℕ) (npos : 0<n) (bound : n≤d+1) : (n:K)≠0 := by
    by_cases eq : n=d+1
    · exact eq.symm ▸ endUnit
    · exact units n npos (by omega)
  rw [show 2*g*g+5*g-2=d+1-1 by omega] at lo
  exact degree_two_guard (m := d+1) (Nat.succ_pos _) mid outer lo hi

/-- If the paid preceding end still sees only g−1 errors, then its
preceding head sees exactly the same number. -/
theorem ResidualBand.anchored_post_terminal_head_rank_if_no_deletion
    {K : Type*} [Field K] {d g : ℕ} (P : ResidualBand K d g)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0) (large : 2≤g) :
    let S := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd S (C₀ ⊓ annih P.W)
    rowIngress S 0 (e (g-1)+1) (e g)<g → e (g+1)=g*g+5*g →
    finrank K (prefixErrors P.W (e (g-1)))=g-1 →
    finrank K (prefixErrors P.W (e (g-2)+1))=g-1 := by
  intro S C₀ e short cut rankB
  obtain ⟨low,mono,_,_,_,_⟩ :=
    P.first_deficient_preceding_error_dimensions_at_terminal_cut origin top tri large short cut
  change g-1≤finrank K (prefixErrors P.W (e (g-2)+1)) at low
  change finrank K (prefixErrors P.W (e (g-2)+1))≤finrank K (prefixErrors P.W (e (g-1))) at mono
  omega

private theorem ResidualBand.anchored_post_terminal_with_clock_data
    {K : Type*} [Field K] {d g : ℕ} (P : ResidualBand K d g)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0) (endUnit : ((d+1:ℕ):K)≠0)
    (top : P.TopPaid) (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (width : d+2=2*g*g+5*g) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C₀ ⊓ annih P.W
    let e := rowEnd T₀ Y
    let b := e (g-1)
    let h := g*g+3*g
    let c := g*g+5*g
    let hc : h≤c := by dsimp only [h,c]; omega
    rowIngress T₀ 0 (e (g-1)+1) (e g)<g → e (g+1)=c →
    let I := PhysicalPrefix (d+1) c
    let W := prefixErrors P.W c
    let D := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    let H := D.ker ⊓ T.ker
    let hdim := finrank K H
    let t := g-hdim
    let L := (Module.finBasis K ((I → K) ⧸ W)).equivFun
    let Q' := L.toLinearMap.comp W.mkQ
    let D' := L.toLinearMap.comp D
    let T' := L.toLinearMap.comp T
    let τ := algebraMap K (RatFunc K)
    ∃ J : (I → K) →ₗ[K] (Fin hdim → K), Function.Surjective J ∧ IsCompl J.ker H ∧
      ∃ (r : ℕ) (U : Matrix I (Fin r) (RatFunc K)) (G : Matrix (Fin r) (Fin r) (RatFunc K))
        (rows : Fin r ↪ PhysicalPrefix (d+1) h),
        0<r ∧ Function.Injective U.mulVecLin ∧ IsUnit G ∧
        Disjoint ((rationalRead D'.toMatrix').ker ⊓ (rationalRead T'.toMatrix').ker)
          (LinearMap.range U.mulVecLin) ∧
        U.submatrix (rows.trans (physicalPrefixInclusion hc)) id=1 ∧
        (∀ i : PhysicalPrefix (d+1) h, ∀ j, (U (physicalPrefixInclusion hc i) j).intDegree≤0) ∧
        (∀ i j, (G i j).intDegree≤0) ∧
        (∀ j, (fun i => U i j)∈rationalPencilKernel T'.toMatrix' D'.toMatrix' 0) ∧
        Q'.toMatrix'.map τ*U.map (parameterShift (1:K))*G=T'.toMatrix'.map τ*U ∧
        (∃ V : Matrix (Fin (t+1) × I) (Fin r) (RatFunc K),
          let A := shiftedChainPencil (t := t) Q' T' D' J
          LinearMap.range V.mulVecLin=(A.map (algebraMap K[X] (RatFunc K))).mulVecLin.ker ∧
          V.submatrix (fun i => (Fin.last t,i)) id=U.map (parameterShift (t:K))) ∧
        rowLevel T₀ Y 0 h=rowLevel T₀ Y 0 c ∧ g≤rowIngress T₀ 0 h c ∧ 0<b ∧
        ∃ bh : b≤h,
        let UB := U.submatrix (physicalPrefixInclusion (bh.trans hc)) id
        ((finrank K (prefixErrors P.W b)=g-1 ∧ UB=0) ∨
          (finrank K (prefixErrors P.W b)=g ∧ ∃ w∈P.W, w≠0 ∧
            ∃ l : Fin r → RatFunc K, UB=vecMulVec (τ ∘ (fun i : PhysicalPrefix (d+1) b => w i.val)) l)) ∧
        let x := fun i : I => P.x i.val
        ∃ (ξ : K) (z : Fin r → K), z≠0 ∧ regularTransferLeading G *ᵥ z=ξ • z ∧
          let eC : I → K := fun i =>
            (fun j => infinityResidue ((rationalRowShift G (U i)-x i • U i) j)) ⬝ᵥ z
          eC∈prefixErrors P.W c ∧ eC≠0 := by
  classical
  intro T₀ C₀ Y e b h c hc short cut I W D T H hdim t L Q' D' T' τ
  let a := e (g-2)+1
  let flag := P.anchored_rows (e := 0) tri origin top
  have cn : c≤d+1 := cut ▸ (rowEnd_le (T := T₀) (Y := Y) (g+1))
  have endRank := P.first_deficient_terminal_rank_of_cut tri origin top cut
  obtain ⟨ab,_,_,flat,_,_,_,_,_,_,_,_,_,paid,_⟩ :=
    flag.first_deficient_cuts_of_terminal_rank (by omega) endRank short
  have raw := P.first_deficient_block_of_terminal_rank tri origin top (by omega : 2≤g) short endRank
  have start : e g+1=h := raw.2.1
  change rowLevel T₀ Y 0 (e g+1)=rowLevel T₀ Y 0 (e (g+1)) at flat
  change rowIngress T₀ 0 (e g+1) (e (g+1))=g at paid
  rw [start,cut] at flat paid
  have hn : 0<h := by dsimp only [h]; omega
  have wide : c=h+2*g := by dsimp only [h,c]; omega
  have shortWidth : c-1+g*g≤d+2 := by
    dsimp only [c]
    rw [Nat.mul_assoc,Nat.two_mul] at width
    omega
  obtain ⟨J,ontoJ,split,r,U,G,rows,pos,full,unit,apart,pivot,regU,regG,pen,trans,chain,
      lower,inject,unit₀,leading,jet⟩ :=
    P.anchored_full_paid_terminal_normalized_clock_jet anchor origin units top tri
      large hn hc cn wide shortWidth flat paid.ge
  have read := (P.weak_plateau_detection tri origin top hn hc cn flat paid.ge le_rfl
    (hc.trans cn)).2.2
  have detect := P.prefixErrors_disjoint_restriction_of_head_read tri origin hc read
  have pay (i : ℕ) (hi : h≤ i) (inside : i≤d+1) : rowKappa T₀ C₀ 0 i+g+1=i :=
    (P.weak_plateau_detection tri origin top hn hc cn flat paid.ge hi inside).2.1
  have dense : rowKappa T₀ C₀ 0 c=rowKappa T₀ C₀ 0 h+2*g := by
    have q := pay h le_rfl (hc.trans cn)
    have r := pay c hc cn
    omega
  let Block := PhysicalInterval (d+1) h c
  let M : Matrix Block Block K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
  obtain ⟨_,_,comm⟩ := full_block_columns M (fun j => P.x j.val)
    (AnchoredRows.full_block P.x T₀ P.primitiveMatrix flag tri hn hc cn flat wide dense)
  obtain ⟨shift,prim,cap⟩ := physicalPrefix_errors_and_proper_clock_cap P.primitiveMatrix
    tri P.x P.W hc detect L U G regU regG pen trans
  let x := fun i : I => P.x i.val
  let V₂ := properQuadraticLeading x U
  let V₁ := properQuadraticFirstJet x U
  let G₀ := regularTransferLeading G
  let G₁ := regularTransferFirstJet G
  have matching := proper_clock_first_jet_matching (fun i : {i : I // x i≠0} => x i.val)
    V₂ V₁ G₀ G₁ jet
  let : Nonempty (Fin r) := ⟨⟨0,pos⟩⟩
  have witness := physicalPrefix_terminal_clock_error_witness P.primitiveMatrix
    P.x P.W hc comm L U G regU regG trans shift prim cap inject leading matching
  have grade := degree_two_guard_of_three_slack_width large width units endUnit
  have eqlow : c-1+g*g-1=2*g*g+5*g-2 := by
    rw [Nat.mul_assoc,Nat.two_mul]
    dsimp only [c]
    omega
  have lower' (v : I → K) (j : Fin r) (nz : ((τ ∘ v) ᵥ* U) j≠0) :
      -(↑(2*g*g+5*g-2) : ℤ)≤(((τ ∘ v) ᵥ* U) j).intDegree := by
    have q := lower v j nz
    rwa [eqlow] at q
  have bh : b≤h := by
    dsimp only [b]
    rw [← start]
    exact (rowEnd_mono (T := T₀) (Y := Y) (Nat.sub_le g 1)).trans (Nat.le_succ _)
  let UB := U.submatrix (physicalPrefixInclusion (bh.trans hc)) id
  have branch :
      (finrank K (prefixErrors P.W b)=g-1 ∧ UB=0) ∨
        (finrank K (prefixErrors P.W b)=g ∧ ∃ w∈P.W, w≠0 ∧
          ∃ l : Fin r → RatFunc K, UB=vecMulVec (τ ∘ (fun i : PhysicalPrefix (d+1) b => w i.val)) l) := by
    by_cases keep : finrank K (prefixErrors P.W b)=g-1
    · obtain ⟨bc,zero⟩ :=
        P.first_deficient_no_deletion_regular_block_collapses_at_terminal_cut origin top tri (by omega)
          grade a b ab rfl rfl short cut keep L U G regU regG unit pen trans lower'
          inject unit₀ leading jet
      exact Or.inl ⟨keep,zero⟩
    · obtain ⟨low,mono,high,_,_,_⟩ :=
        P.first_deficient_preceding_error_dimensions_at_terminal_cut origin top tri (by omega) short cut
      change g-1≤finrank K (prefixErrors P.W a) at low
      change finrank K (prefixErrors P.W a)≤finrank K (prefixErrors P.W b) at mono
      change finrank K (prefixErrors P.W b)≤g at high
      have rankB : finrank K (prefixErrors P.W b)=g := by omega
      by_cases rankA : finrank K (prefixErrors P.W a)=g-1
      ·
        have rise : finrank K (prefixErrors P.W a)<finrank K (prefixErrors P.W b) := by omega
        let Block := PhysicalInterval (d+1) a b
        obtain ⟨w,hw,invis,head,live⟩ :=
          P.first_deficient_preceding_supported_invisible_at_terminal_cut origin top tri (by omega) a b
            rfl rfl short cut rise
        obtain ⟨j,hj⟩ : ∃ j : Block, w j.val≠0 := by
          by_contra! none
          exact live (funext none)
        let p := physicalIntervalInclusion (n := d+1) (c := b) (Nat.succ_pos (e (g-2))) j
        have pNZ : w p.val≠0 := hj
        have wNZ : w≠0 := fun z => pNZ (congrFun z p.val)
        obtain ⟨bc,line⟩ :=
          P.first_deficient_late_pivot_regular_block_collapses_at_terminal_cut origin top tri (by omega)
            grade a b ab w hw p rfl rfl short cut rankA rankB invis (fun i => head i.val i.property.2) pNZ
            L U G regU regG unit pen trans lower' inject unit₀ leading jet
        exact Or.inr ⟨rankB,w,hw,wNZ,_,line⟩
      · have fullA : finrank K (prefixErrors P.W a)=g := by omega
        let Z := P.W ⊓ annih (rowGraph T₀ 0 b)
        have dimZ : finrank K Z=1 :=
          (P.first_deficient_preceding_invisible_line_at_terminal_cut origin top tri (by omega : 2≤g) short cut).2
        obtain ⟨w,hwZ,wNZ⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
          (Submodule.one_le_finrank_iff.mp dimZ.ge)
        let A := PhysicalPrefix (d+1) a
        let R : (Fin (d+1) → K) →ₗ[K] (A → K) := LinearMap.funLeft K K Subtype.val
        let F := R.domRestrict P.W
        have dimF := F.finrank_range_add_finrank_ker
        rw [show F=R.domRestrict P.W from rfl,LinearMap.range_domRestrict] at dimF
        change finrank K (prefixErrors P.W a)+finrank K F.ker=finrank K P.W at dimF
        rw [fullA,raw.1] at dimF
        have dw : finrank K F.ker=0 := Nat.add_left_cancel (dimF.trans (Nat.add_zero g).symm)
        obtain ⟨p,pNZ⟩ : ∃ p : A, w p.val≠0 := by
          by_contra! none
          have mem : (⟨w,hwZ.1⟩ : P.W)∈F.ker := LinearMap.mem_ker.mpr (funext none)
          rw [Submodule.finrank_eq_zero.mp dw] at mem
          exact wNZ (congrArg Subtype.val ((Submodule.mem_bot _).mp mem))
        obtain ⟨ξ,z,_,eig,err,live⟩ := witness
        obtain ⟨bc,_,line⟩ :=
          P.first_deficient_early_pivot_regular_block_collapses_at_terminal_cut origin top tri
            (by omega : 2≤g) grade a b ab w hwZ.1 p rfl rfl short cut fullA rankB hwZ.2 pNZ
            L U G regU regG unit pen trans lower' ⟨ξ,z,eig,err,live⟩ inject unit₀ leading jet
        exact Or.inr ⟨rankB,w,hwZ.1,wNZ,_,line⟩
  exact ⟨J,ontoJ,split,r,U,G,rows,pos,full,unit,apart,pivot,regU,regG,pen,trans,chain,
    flat,paid.ge,(Nat.succ_pos _).trans_le ab,bh,branch,witness⟩

/-- At the literal post-terminal debit and no deletion, the normalized
guarded moving plane exists and its actual preceding restriction
vanishes. This does not assert the scalar continuation or suffix. -/
theorem ResidualBand.anchored_post_terminal_no_deletion_normalized_transfer
    {K : Type*} [Field K] {d g : ℕ} (P : ResidualBand K d g)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0) (endUnit : ((d+1:ℕ):K)≠0)
    (top : P.TopPaid) (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (width : d+2=2*g*g+5*g) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C₀ ⊓ annih P.W
    let e := rowEnd T₀ Y
    let b := e (g-1)
    let h := g*g+3*g
    let c := g*g+5*g
    let hc : h≤c := by dsimp only [h,c]; omega
    rowIngress T₀ 0 (e (g-1)+1) (e g)<g → e (g+1)=c →
    finrank K (prefixErrors P.W b)=g-1 →
    let I := PhysicalPrefix (d+1) c
    let W := prefixErrors P.W c
    let D := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    let H := D.ker ⊓ T.ker
    let hdim := finrank K H
    let t := g-hdim
    let L := (Module.finBasis K ((I → K) ⧸ W)).equivFun
    let Q' := L.toLinearMap.comp W.mkQ
    let D' := L.toLinearMap.comp D
    let T' := L.toLinearMap.comp T
    let τ := algebraMap K (RatFunc K)
    ∃ J : (I → K) →ₗ[K] (Fin hdim → K), Function.Surjective J ∧ IsCompl J.ker H ∧
      ∃ (r : ℕ) (U : Matrix I (Fin r) (RatFunc K)) (G : Matrix (Fin r) (Fin r) (RatFunc K))
        (rows : Fin r ↪ PhysicalPrefix (d+1) h),
        0<r ∧ Function.Injective U.mulVecLin ∧ IsUnit G ∧
        Disjoint ((rationalRead D'.toMatrix').ker ⊓ (rationalRead T'.toMatrix').ker)
          (LinearMap.range U.mulVecLin) ∧
        U.submatrix (rows.trans (physicalPrefixInclusion hc)) id=1 ∧
        (∀ i : PhysicalPrefix (d+1) h, ∀ j, (U (physicalPrefixInclusion hc i) j).intDegree≤0) ∧
        (∀ i j, (G i j).intDegree≤0) ∧
        (∀ j, (fun i => U i j)∈rationalPencilKernel T'.toMatrix' D'.toMatrix' 0) ∧
        Q'.toMatrix'.map τ*U.map (parameterShift (1:K))*G=T'.toMatrix'.map τ*U ∧
        (∃ V : Matrix (Fin (t+1) × I) (Fin r) (RatFunc K),
          let A := shiftedChainPencil (t := t) Q' T' D' J
          LinearMap.range V.mulVecLin=(A.map (algebraMap K[X] (RatFunc K))).mulVecLin.ker ∧
          V.submatrix (fun i => (Fin.last t,i)) id=U.map (parameterShift (t:K))) ∧
        ∃ bc : b≤c, U.submatrix (physicalPrefixInclusion bc) id=0 := by
  intro T₀ C₀ Y e b h c hc short cut rankB I W D T H hdim t L Q' D' T' τ
  obtain ⟨J,ontoJ,split,r,U,G,rows,pos,full,unit,apart,pivot,regU,regG,pen,trans,chain,
      _,_,_,bh,branch,_⟩ :=
    P.anchored_post_terminal_with_clock_data anchor origin units endUnit top tri large width short cut
  have only := branch.resolve_right (fun z => by
    have eq := z.1
    change finrank K (prefixErrors P.W b)=g at eq
    omega)
  exact ⟨J,ontoJ,split,r,U,G,rows,pos,full,unit,apart,pivot,regU,regG,pen,trans,chain,
    bh.trans hc,only.2⟩

/-- Once a paid terminal head detects the errors, the same
first-visible line and its constant residue are obtained from
the actual preceding profile, independent of the absolute cuts. -/
theorem ResidualBand.paid_terminal_first_visible_line_of_preceding
    {K κ β : Type*} [Field K] [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β]
    {d g b h c : ℕ} (P : ResidualBand K d g)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0) (g₀ : 0<g)
    (b₀ : 0<b) (bh : b≤h) (hc : h≤c) (cn : c≤d+1)
    (L : ((PhysicalPrefix (d+1) c → K) ⧸ prefixErrors P.W c) ≃ₗ[K] (κ → K))
    (U : Matrix (PhysicalPrefix (d+1) c) β (RatFunc K)) (G : Matrix β β (RatFunc K))
    (unit : IsUnit G) :
    let S := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C₀ ⊓ annih P.W
    rowLevel S Y 0 h=rowLevel S Y 0 c → g≤rowIngress S 0 h c →
    let I := PhysicalPrefix (d+1) c
    let x := fun i : I => P.x i.val
    let τ := algebraMap K (RatFunc K)
    let Q := (L.toLinearMap.comp (prefixErrors P.W c).mkQ).toMatrix'
    let D := (L.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W c)).toMatrix'
    let T := (L.toLinearMap.comp (prefixClock P.x P.W c)).toMatrix'
    (∀ i : PhysicalPrefix (d+1) h, ∀ j, (U (physicalPrefixInclusion hc i) j).intDegree≤0) →
    (∀ i j, (G i j).intDegree≤0) →
    T.map τ*U=(RatFunc.X : RatFunc K) • (D.map τ*U) →
    Q.map τ*U.map (parameterShift (1:K))*G=T.map τ*U →
    let UB := U.submatrix (physicalPrefixInclusion (bh.trans hc)) id
    ((finrank K (prefixErrors P.W b)=g-1 ∧ UB=0) ∨
      (finrank K (prefixErrors P.W b)=g ∧ ∃ w∈P.W, w≠0 ∧
        ∃ l : β → RatFunc K, UB=vecMulVec (τ ∘ (fun i : PhysicalPrefix (d+1) b => w i.val)) l)) →
    (∃ (ξ : K) (z : β → K), z≠0 ∧ regularTransferLeading G *ᵥ z=ξ • z ∧
      let eC : I → K := fun i =>
        (fun j => infinityResidue ((rationalRowShift G (U i)-x i • U i) j)) ⬝ᵥ z
      eC∈prefixErrors P.W c ∧ eC≠0) →
        Disjoint (prefixPrimitive P.primitiveMatrix P.W h).ker (prefixErrors P.W h) ∧
        ∃ (F : ℕ) (Fh : F≤h), finrank K (prefixErrors P.W F)=g ∧
          (∀ j<F, finrank K (prefixErrors P.W j)<g) ∧
          ∃ w∈P.W, ∃ p : PhysicalPrefix (d+1) F, w p.val≠0 ∧
            let UF := U.submatrix (physicalPrefixInclusion (Fh.trans hc)) id
            let l : β → RatFunc K := fun j => τ ((w p.val)⁻¹)*UF p j
            let wF : PhysicalPrefix (d+1) F → K := fun i => w i.val
            UF=vecMulVec (τ ∘ wF) l ∧
            (∃ (ξ : K) (z : β → K),
              regularTransferLeading G *ᵥ z=ξ • z ∧ (infinityResidue ∘ l) ⬝ᵥ z≠0) ∧
            (∃ wX∈P.W, ∀ i : PhysicalPrefix (d+1) F, P.x i.val*w i.val=wX i.val) ∧
            wF∈(prefixPrimitive P.primitiveMatrix P.W F).ker := by
  classical
  intro S C₀ Y flat paid I x τ Q D T regU regG penCol trans UB branch witness
  let W := prefixErrors P.W c
  have hn : 0<h := b₀.trans_le bh
  have read := (P.weak_plateau_detection tri origin top hn hc cn flat paid le_rfl
    (hc.trans cn)).2.2
  have detect := P.prefixErrors_disjoint_restriction_of_head_read tri origin hc read
  have sep : Disjoint (prefixPrimitive P.primitiveMatrix P.W h).ker (prefixErrors P.W h) :=
    P.prefix_primitive_disjoint_of_head_read tri origin le_rfl read
  have rankD := (P.anchored_supported_block_kernel tri origin top hn hc cn flat paid).2.1
  have rankC : finrank K W=g :=
    ((P.anchored_prefix_primitive_duality origin top tri (hn.trans_le hc) cn).2.1).symm.trans rankD
  have rankW : finrank K P.W=g :=
    le_antisymm P.rank (calc
      g = finrank K W := rankC.symm
      _ ≤ finrank K P.W := Submodule.finrank_map_le _ _)
  have rankH : finrank K (prefixErrors P.W h)=g :=
    (prefixErrors_finrank_eq_of_disjoint_restriction P.W hc detect).trans rankC
  obtain ⟨F,Fh,rankF,first,w,hw,p,p0,line⟩ :=
    physicalPrefix_first_full_visible_line b₀ bh hc (hc.trans cn) g₀
      P.primitiveMatrix tri P.x P.W rankW rankH L U G unit penCol trans
      branch
  obtain ⟨residue,clockLift,primitive⟩ := physicalPrefix_visible_line_clock_residue
    Fh hc P.primitiveMatrix tri P.x P.W L U G w hw p (rankF.trans rankC.symm)
      penCol trans regU regG line witness
  exact ⟨sep,F,Fh,rankF,first,w,hw,p,p0,line,residue,clockLift,primitive⟩

/-- The same normalized moving plane supplies the first fully
visible error line at the unchanged paid terminal cut, in all
three preceding allocations. The early deletion uses that
plane's own nonzero terminal clock-error witness. -/
theorem ResidualBand.anchored_post_terminal_first_visible_line
    {K : Type*} [Field K] {d g : ℕ} (P : ResidualBand K d g)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0) (endUnit : ((d+1:ℕ):K)≠0)
    (top : P.TopPaid) (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (width : d+2=2*g*g+5*g) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C₀ ⊓ annih P.W
    let e := rowEnd T₀ Y
    let b := e (g-1)
    let h := g*g+3*g
    let c := g*g+5*g
    let hc : h≤c := by dsimp only [h,c]; omega
    rowIngress T₀ 0 (e (g-1)+1) (e g)<g → e (g+1)=c →
    let I := PhysicalPrefix (d+1) c
    let W := prefixErrors P.W c
    let D := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    let H := D.ker ⊓ T.ker
    let hdim := finrank K H
    let t := g-hdim
    let L := (Module.finBasis K ((I → K) ⧸ W)).equivFun
    let Q' := L.toLinearMap.comp W.mkQ
    let D' := L.toLinearMap.comp D
    let T' := L.toLinearMap.comp T
    let τ := algebraMap K (RatFunc K)
    ∃ J : (I → K) →ₗ[K] (Fin hdim → K), Function.Surjective J ∧ IsCompl J.ker H ∧
      ∃ (r : ℕ) (U : Matrix I (Fin r) (RatFunc K)) (G : Matrix (Fin r) (Fin r) (RatFunc K))
        (rows : Fin r ↪ PhysicalPrefix (d+1) h),
        0<r ∧ Function.Injective U.mulVecLin ∧ IsUnit G ∧
        Disjoint ((rationalRead D'.toMatrix').ker ⊓ (rationalRead T'.toMatrix').ker)
          (LinearMap.range U.mulVecLin) ∧
        U.submatrix (rows.trans (physicalPrefixInclusion hc)) id=1 ∧
        (∀ i : PhysicalPrefix (d+1) h, ∀ j, (U (physicalPrefixInclusion hc i) j).intDegree≤0) ∧
        (∀ i j, (G i j).intDegree≤0) ∧
        (∀ j, (fun i => U i j)∈rationalPencilKernel T'.toMatrix' D'.toMatrix' 0) ∧
        Q'.toMatrix'.map τ*U.map (parameterShift (1:K))*G=T'.toMatrix'.map τ*U ∧
        (∃ V : Matrix (Fin (t+1) × I) (Fin r) (RatFunc K),
          let A := shiftedChainPencil (t := t) Q' T' D' J
          LinearMap.range V.mulVecLin=(A.map (algebraMap K[X] (RatFunc K))).mulVecLin.ker ∧
          V.submatrix (fun i => (Fin.last t,i)) id=U.map (parameterShift (t:K))) ∧
        (finrank K (prefixErrors P.W b)=g-1 → ∃ bc : b≤c,
          U.submatrix (physicalPrefixInclusion bc) id=0) ∧
        Disjoint (prefixPrimitive P.primitiveMatrix P.W h).ker (prefixErrors P.W h) ∧
        ∃ (F : ℕ) (Fh : F≤h), finrank K (prefixErrors P.W F)=g ∧
          (∀ j<F, finrank K (prefixErrors P.W j)<g) ∧
          ∃ w∈P.W, ∃ p : PhysicalPrefix (d+1) F, w p.val≠0 ∧
            let UF := U.submatrix (physicalPrefixInclusion (Fh.trans hc)) id
            let l : Fin r → RatFunc K := fun j => τ ((w p.val)⁻¹)*UF p j
            let wF : PhysicalPrefix (d+1) F → K := fun i => w i.val
            UF=vecMulVec (τ ∘ wF) l ∧
            (∃ (ξ : K) (z : Fin r → K),
              regularTransferLeading G *ᵥ z=ξ • z ∧ (infinityResidue ∘ l) ⬝ᵥ z≠0) ∧
            (∃ wX∈P.W, ∀ i : PhysicalPrefix (d+1) F, P.x i.val*w i.val=wX i.val) ∧
            wF∈(prefixPrimitive P.primitiveMatrix P.W F).ker := by
  classical
  intro T₀ C₀ Y e b h c hc short cut I W D T H hdim t L Q' D' T' τ
  obtain ⟨J,ontoJ,split,r,U,G,rows,pos,full,unit,apart,pivot,regU,regG,pen,trans,chain,
      flat,paid,b0,bh,branch,witness⟩ :=
    P.anchored_post_terminal_with_clock_data anchor origin units endUnit top tri large width short cut
  have cn : c≤d+1 := cut ▸ (rowEnd_le (T := T₀) (Y := Y) (g+1))
  have penCol : T'.toMatrix'.map τ*U=(RatFunc.X : RatFunc K) • (D'.toMatrix'.map τ*U) := by
    simpa only [map_zero,add_zero] using
      (rationalPencil_columns_iff_matrix T'.toMatrix' D'.toMatrix' 0 U).mp pen
  have zero (rankB : finrank K (prefixErrors P.W b)=g-1) :
      ∃ bc : b≤c, U.submatrix (physicalPrefixInclusion bc) id=0 := by
    have only := branch.resolve_right (fun z => by
      have eq := z.1
      change finrank K (prefixErrors P.W b)=g at eq
      omega)
    exact ⟨bh.trans hc,only.2⟩
  have lineData := P.paid_terminal_first_visible_line_of_preceding origin top tri (by omega)
    b0 bh hc cn L U G unit flat paid regU regG penCol trans branch witness
  exact ⟨J,ontoJ,split,r,U,G,rows,pos,full,unit,apart,pivot,regU,regG,pen,trans,chain,zero,lineData⟩

/-- At preceding head rank g−1, the same normalized shorter plane
covers both no deletion and the actual late pivot. Both supply
the first full-visible line and its constant clock-error residue. -/
theorem ResidualBand.anchored_post_terminal_low_head_rank_first_visible_line
    {K : Type*} [Field K] {d g : ℕ} (P : ResidualBand K d g)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0) (endUnit : ((d+1:ℕ):K)≠0)
    (top : P.TopPaid) (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (width : d+2=2*g*g+5*g) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C₀ ⊓ annih P.W
    let e := rowEnd T₀ Y
    let a := e (g-2)+1
    let b := e (g-1)
    let h := g*g+3*g
    let c := g*g+5*g
    let hc : h≤c := by dsimp only [h,c]; omega
    rowIngress T₀ 0 (e (g-1)+1) (e g)<g → e (g+1)=c →
    finrank K (prefixErrors P.W a)=g-1 →
    let I := PhysicalPrefix (d+1) c
    let W := prefixErrors P.W c
    let D := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    let H := D.ker ⊓ T.ker
    let hdim := finrank K H
    let t := g-hdim
    let L := (Module.finBasis K ((I → K) ⧸ W)).equivFun
    let Q' := L.toLinearMap.comp W.mkQ
    let D' := L.toLinearMap.comp D
    let T' := L.toLinearMap.comp T
    let τ := algebraMap K (RatFunc K)
    ∃ J : (I → K) →ₗ[K] (Fin hdim → K), Function.Surjective J ∧ IsCompl J.ker H ∧
      ∃ (r : ℕ) (U : Matrix I (Fin r) (RatFunc K)) (G : Matrix (Fin r) (Fin r) (RatFunc K))
        (rows : Fin r ↪ PhysicalPrefix (d+1) h),
        0<r ∧ Function.Injective U.mulVecLin ∧ IsUnit G ∧
        Disjoint ((rationalRead D'.toMatrix').ker ⊓ (rationalRead T'.toMatrix').ker)
          (LinearMap.range U.mulVecLin) ∧
        U.submatrix (rows.trans (physicalPrefixInclusion hc)) id=1 ∧
        (∀ i : PhysicalPrefix (d+1) h, ∀ j, (U (physicalPrefixInclusion hc i) j).intDegree≤0) ∧
        (∀ i j, (G i j).intDegree≤0) ∧
        (∀ j, (fun i => U i j)∈rationalPencilKernel T'.toMatrix' D'.toMatrix' 0) ∧
        Q'.toMatrix'.map τ*U.map (parameterShift (1:K))*G=T'.toMatrix'.map τ*U ∧
        (∃ V : Matrix (Fin (t+1) × I) (Fin r) (RatFunc K),
          let A := shiftedChainPencil (t := t) Q' T' D' J
          LinearMap.range V.mulVecLin=(A.map (algebraMap K[X] (RatFunc K))).mulVecLin.ker ∧
          V.submatrix (fun i => (Fin.last t,i)) id=U.map (parameterShift (t:K))) ∧
        (finrank K (prefixErrors P.W b)=g-1 → ∃ bc : b≤c,
          U.submatrix (physicalPrefixInclusion bc) id=0) ∧
        Disjoint (prefixPrimitive P.primitiveMatrix P.W h).ker (prefixErrors P.W h) ∧
        ∃ (F : ℕ) (Fh : F≤h), finrank K (prefixErrors P.W F)=g ∧
          (∀ j<F, finrank K (prefixErrors P.W j)<g) ∧
          ∃ w∈P.W, ∃ p : PhysicalPrefix (d+1) F, w p.val≠0 ∧
            let UF := U.submatrix (physicalPrefixInclusion (Fh.trans hc)) id
            let l : Fin r → RatFunc K := fun j => τ ((w p.val)⁻¹)*UF p j
            let wF : PhysicalPrefix (d+1) F → K := fun i => w i.val
            UF=vecMulVec (τ ∘ wF) l ∧
            (∃ (ξ : K) (z : Fin r → K),
              regularTransferLeading G *ᵥ z=ξ • z ∧ (infinityResidue ∘ l) ⬝ᵥ z≠0) ∧
            (∃ wX∈P.W, ∀ i : PhysicalPrefix (d+1) F, P.x i.val*w i.val=wX i.val) ∧
            wF∈(prefixPrimitive P.primitiveMatrix P.W F).ker := by
  intro T₀ C₀ Y e a b h c hc short cut _
  exact P.anchored_post_terminal_first_visible_line anchor origin units endUnit top tri large width short cut

/-- The actual shorter no-deletion bank supplies a first fully visible
error line with nonzero constant residue on an eigendirection of the
same normalized transfer, before scalar continuation. -/
theorem ResidualBand.anchored_post_terminal_no_deletion_first_visible_line
    {K : Type*} [Field K] {d g : ℕ} (P : ResidualBand K d g)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0) (endUnit : ((d+1:ℕ):K)≠0)
    (top : P.TopPaid) (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (width : d+2=2*g*g+5*g) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C₀ ⊓ annih P.W
    let e := rowEnd T₀ Y
    let b := e (g-1)
    let h := g*g+3*g
    let c := g*g+5*g
    let hc : h≤c := by dsimp only [h,c]; omega
    rowIngress T₀ 0 (e (g-1)+1) (e g)<g → e (g+1)=c →
    finrank K (prefixErrors P.W b)=g-1 →
    let I := PhysicalPrefix (d+1) c
    let W := prefixErrors P.W c
    let D := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    let H := D.ker ⊓ T.ker
    let hdim := finrank K H
    let t := g-hdim
    let L := (Module.finBasis K ((I → K) ⧸ W)).equivFun
    let Q' := L.toLinearMap.comp W.mkQ
    let D' := L.toLinearMap.comp D
    let T' := L.toLinearMap.comp T
    let τ := algebraMap K (RatFunc K)
    ∃ J : (I → K) →ₗ[K] (Fin hdim → K), Function.Surjective J ∧ IsCompl J.ker H ∧
      ∃ (r : ℕ) (U : Matrix I (Fin r) (RatFunc K)) (G : Matrix (Fin r) (Fin r) (RatFunc K))
        (rows : Fin r ↪ PhysicalPrefix (d+1) h),
        0<r ∧ Function.Injective U.mulVecLin ∧ IsUnit G ∧
        Disjoint ((rationalRead D'.toMatrix').ker ⊓ (rationalRead T'.toMatrix').ker)
          (LinearMap.range U.mulVecLin) ∧
        U.submatrix (rows.trans (physicalPrefixInclusion hc)) id=1 ∧
        (∀ i : PhysicalPrefix (d+1) h, ∀ j, (U (physicalPrefixInclusion hc i) j).intDegree≤0) ∧
        (∀ i j, (G i j).intDegree≤0) ∧
        (∀ j, (fun i => U i j)∈rationalPencilKernel T'.toMatrix' D'.toMatrix' 0) ∧
        Q'.toMatrix'.map τ*U.map (parameterShift (1:K))*G=T'.toMatrix'.map τ*U ∧
        (∃ V : Matrix (Fin (t+1) × I) (Fin r) (RatFunc K),
          let A := shiftedChainPencil (t := t) Q' T' D' J
          LinearMap.range V.mulVecLin=(A.map (algebraMap K[X] (RatFunc K))).mulVecLin.ker ∧
          V.submatrix (fun i => (Fin.last t,i)) id=U.map (parameterShift (t:K))) ∧
        (∃ bc : b≤c, U.submatrix (physicalPrefixInclusion bc) id=0) ∧
        Disjoint (prefixPrimitive P.primitiveMatrix P.W h).ker (prefixErrors P.W h) ∧
        ∃ (F : ℕ) (Fh : F≤h), finrank K (prefixErrors P.W F)=g ∧
          (∀ j<F, finrank K (prefixErrors P.W j)<g) ∧
          ∃ w∈P.W, ∃ p : PhysicalPrefix (d+1) F, w p.val≠0 ∧
            let UF := U.submatrix (physicalPrefixInclusion (Fh.trans hc)) id
            let l : Fin r → RatFunc K := fun j => τ ((w p.val)⁻¹)*UF p j
            let wF : PhysicalPrefix (d+1) F → K := fun i => w i.val
            UF=vecMulVec (τ ∘ wF) l ∧
            (∃ (ξ : K) (z : Fin r → K),
              regularTransferLeading G *ᵥ z=ξ • z ∧ (infinityResidue ∘ l) ⬝ᵥ z≠0) ∧
            (∃ wX∈P.W, ∀ i : PhysicalPrefix (d+1) F, P.x i.val*w i.val=wX i.val) ∧
            wF∈(prefixPrimitive P.primitiveMatrix P.W F).ker := by
  intro T₀ C₀ Y e b h c hc short cut rankB I W D T H hdim t L Q' D' T' τ
  have rankA := P.anchored_post_terminal_head_rank_if_no_deletion origin top tri (by omega) short cut rankB
  obtain ⟨J,ontoJ,split,r,U,G,rows,pos,full,unit,apart,pivot,regU,regG,pen,trans,chain,zero,sep,data⟩ :=
    P.anchored_post_terminal_low_head_rank_first_visible_line anchor origin units endUnit top tri large width
      short cut rankA
  exact ⟨J,ontoJ,split,r,U,G,rows,pos,full,unit,apart,pivot,regU,regG,pen,trans,chain,zero rankB,sep,data⟩

end RKResearch.Certified.Graded.Chronological
