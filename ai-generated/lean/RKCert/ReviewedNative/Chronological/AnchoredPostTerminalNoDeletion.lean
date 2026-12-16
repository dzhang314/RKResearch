module

public import RKCert.ReviewedNative.Chronological.AnchoredPaidTerminalJet
public import RKCert.ReviewedNative.Chronological.AnchoredNoDeletionRegularBlockCollapse
public import RKCert.ReviewedNative.Chronological.AnchoredTerminalClockErrorResidue
public import RKCert.ReviewedNative.Chronological.AnchoredFirstVisiblePrefixSelection
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

public section

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module Polynomial Reverse

set_option maxHeartbeats 1500000

private theorem ResidualBand.anchored_post_terminal_no_deletion_with_clock_data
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
        rowLevel T₀ Y 0 h=rowLevel T₀ Y 0 c ∧ g≤rowIngress T₀ 0 h c ∧ 0<b ∧ b≤h ∧
        let x := fun i : I => P.x i.val
        let V₂ := properQuadraticLeading x U
        let V₁ := properQuadraticFirstJet x U
        let G₀ := regularTransferLeading G
        let G₁ := regularTransferFirstJet G
        Function.Injective V₂.mulVecLin ∧
        (∀ i j, (V₂*G₀) i j=x i.val*V₂ i j) ∧
        (∀ i j, ((V₁+(2:K) • V₂)*G₀+V₂*G₁) i j=x i.val*V₁ i j) := by
  classical
  intro T₀ C₀ Y e b h c hc short cut rankB I W D T H hdim t L Q' D' T' τ
  let a := e (g-2)+1
  let flag := P.anchored_rows (e := 0) tri origin top
  have cn : c≤d+1 := cut ▸ (rowEnd_le (T := T₀) (Y := Y) (g+1))
  have endPaid := flag.paid (e (g+1)) (by simpa only [Nat.add_zero,cut] using cn)
  change e (g+1)+0≤rowKappa T₀ C₀ 0 (e (g+1))+(g+1) at endPaid
  have endRank : g*g+4*g≤rowKappa T₀ C₀ 0 (e (g+1))+1 := by
    rw [Nat.add_zero,cut] at endPaid
    rw [cut]
    change g*g+5*g≤rowKappa T₀ C₀ 0 c+(g+1) at endPaid
    omega
  obtain ⟨ab,pc,_,flat,_,_,_,_,_,_,_,entry,_,paid,_⟩ :=
    flag.first_deficient_cuts_of_terminal_rank (by omega) endRank short
  have start : e g+1=h := by
    have count := (P.weak_plateau_detection tri origin top (Nat.succ_pos _) pc
      (rowEnd_le _) flat paid.ge le_rfl (pc.trans (rowEnd_le _))).2.1
    change rowKappa T₀ C₀ 0 (e g+1)+g+1=e g+1 at count
    change rowKappa T₀ C₀ 0 (e g+1)=g*g+2*g-1 at entry
    rw [entry] at count
    have pos : 0<g*g := Nat.mul_pos (by omega) (by omega)
    dsimp only [h]
    omega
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
  have grade (k : ℤ) (lo : -(↑(2*g*g+5*g-2) : ℤ)≤k) (hi : k≤0) : (k:K)-2≠0 := by
    rw [show 2*g*g+5*g-2=d+1-1 by omega] at lo
    exact degree_two_guard (m := d+1) (Nat.succ_pos _) mid outer lo hi
  have eqlow : c-1+g*g-1=2*g*g+5*g-2 := by
    rw [Nat.mul_assoc,Nat.two_mul]
    dsimp only [c]
    omega
  have lower' (v : I → K) (j : Fin r) (nz : ((τ ∘ v) ᵥ* U) j≠0) :
      -(↑(2*g*g+5*g-2) : ℤ)≤(((τ ∘ v) ᵥ* U) j).intDegree := by
    have q := lower v j nz
    rwa [eqlow] at q
  obtain ⟨bc,zero⟩ :=
    P.first_deficient_no_deletion_regular_block_collapses_at_terminal_cut origin top tri (by omega)
      grade a b ab rfl rfl short cut rankB L U G regU regG unit pen trans lower'
      inject unit₀ leading jet
  have bh : b≤h := by
    dsimp only [b]
    rw [← start]
    exact (rowEnd_mono (T := T₀) (Y := Y) (Nat.sub_le g 1)).trans (Nat.le_succ _)
  exact ⟨J,ontoJ,split,r,U,G,rows,pos,full,unit,apart,pivot,regU,regG,pen,trans,chain,
    ⟨bc,zero⟩,flat,paid.ge,(Nat.succ_pos _).trans_le ab,bh,inject,leading,jet⟩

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
  obtain ⟨J,ontoJ,split,r,U,G,rows,pos,full,unit,apart,pivot,regU,regG,pen,trans,chain,zero,
      _,_,_,_,_,_,_⟩ :=
    P.anchored_post_terminal_no_deletion_with_clock_data anchor origin units endUnit top tri large width
      short cut rankB
  exact ⟨J,ontoJ,split,r,U,G,rows,pos,full,unit,apart,pivot,regU,regG,pen,trans,chain,zero⟩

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
  classical
  intro T₀ C₀ Y e b h c hc short cut rankB I W D T H hdim t L Q' D' T' τ
  obtain ⟨J,ontoJ,split,r,U,G,rows,pos,full,unit,apart,pivot,regU,regG,pen,trans,chain,zero,
      flat,paid,b0,bh,inject,leading,jet⟩ :=
    P.anchored_post_terminal_no_deletion_with_clock_data anchor origin units endUnit top tri large width
      short cut rankB
  have cn : c≤d+1 := cut ▸ (rowEnd_le (T := T₀) (Y := Y) (g+1))
  have hn : 0<h := by dsimp only [h]; omega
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
  have wide : c=h+2*g := by dsimp only [h,c]; omega
  have pay (i : ℕ) (hi : h≤ i) (inb : i≤d+1) : rowKappa T₀ C₀ 0 i+g+1=i :=
    (P.weak_plateau_detection tri origin top hn hc cn flat paid hi inb).2.1
  have dense : rowKappa T₀ C₀ 0 c=rowKappa T₀ C₀ 0 h+2*g := by
    have a := pay h le_rfl (hc.trans cn)
    have b := pay c hc cn
    omega
  let Block := PhysicalInterval (d+1) h c
  let M : Matrix Block Block K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
  obtain ⟨_,_,comm⟩ := full_block_columns M (fun j => P.x j.val)
    (AnchoredRows.full_block P.x T₀ P.primitiveMatrix (P.anchored_rows (e := 0) tri origin top)
      tri hn hc cn flat wide dense)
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
  have penCol : T'.toMatrix'.map τ*U=(RatFunc.X : RatFunc K) • (D'.toMatrix'.map τ*U) := by
    simpa only [map_zero,add_zero] using
      (rationalPencil_columns_iff_matrix T'.toMatrix' D'.toMatrix' 0 U).mp pen
  have zeroB : U.submatrix (physicalPrefixInclusion (bh.trans hc)) id=0 := by
    obtain ⟨bc,z⟩ := zero
    exact z
  obtain ⟨F,Fh,rankF,first,w,hw,p,p0,line⟩ :=
    physicalPrefix_first_full_visible_line b0 bh hc (hc.trans cn) (by omega : 0<g)
      P.primitiveMatrix tri P.x P.W rankW rankH L U G unit penCol trans
      (Or.inl ⟨rankB,zeroB⟩)
  obtain ⟨residue,clockLift,primitive⟩ := physicalPrefix_visible_line_clock_residue
    Fh hc P.primitiveMatrix tri P.x P.W L U G w hw p (rankF.trans rankC.symm)
      penCol trans regU regG line witness
  exact ⟨J,ontoJ,split,r,U,G,rows,pos,full,unit,apart,pivot,regU,regG,pen,trans,chain,zero,sep,
    F,Fh,rankF,first,w,hw,p,p0,line,residue,clockLift,primitive⟩

end RKResearch.Certified.Graded.Chronological
