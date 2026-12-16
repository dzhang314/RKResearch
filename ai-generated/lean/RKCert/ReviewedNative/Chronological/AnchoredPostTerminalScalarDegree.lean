module

public import RKCert.ReviewedNative.Chronological.AnchoredPostTerminalScalarContinuation
import RKCert.ReviewedNative.Chronological.RationalPrimitiveColumnProfile
import RKCert.ReviewedNative.Chronological.RationalScalarClockDenominator
import RKCert.ReviewedNative.Chronological.RationalTransferReflection
import Lean.Elab.Tactic.Omega

public section

/-! # The actual degree gap and scalar shift in the shorter no-deletion bank -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module Polynomial Reverse

set_option maxHeartbeats 1600000

/-- On a paid full terminal block the actual polynomial outer
profile has a proper maximal row, the head is two degrees lower,
and the cleared affine shift is precisely that maximal degree. -/
theorem ResidualBand.paid_full_terminal_scalar_degree_of_outer_profile
    {K κ : Type*} [Field K] [Fintype κ] [DecidableEq κ]
    {d g h c r : ℕ} (P : ResidualBand K d g)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (hn : 0<h) (hc : h≤c) (cn : c≤d+1) (wide : c=h+2*g)
    (L : ((PhysicalPrefix (d+1) c → K) ⧸ prefixErrors P.W c) ≃ₗ[K] (κ → K))
    (U : Matrix (PhysicalPrefix (d+1) c) (Fin r) (RatFunc K))
    (G : Matrix (Fin r) (Fin r) (RatFunc K))
    (rows : Fin r ↪ PhysicalPrefix (d+1) h)
    (p : PhysicalPrefix (d+1) c → K[X]) (f : Fin r → RatFunc K) (μ ε : K) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C₀ ⊓ annih P.W
    rowLevel T₀ Y 0 h=rowLevel T₀ Y 0 c → g≤rowIngress T₀ 0 h c →
    let I := PhysicalPrefix (d+1) c
    let W := prefixErrors P.W c
    let Q' := L.toLinearMap.comp W.mkQ
    let D' := L.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W c)
    let T' := L.toLinearMap.comp (prefixClock P.x P.W c)
    let τ := algebraMap K (RatFunc K)
    let ρ := algebraMap K[X] (RatFunc K)
    U.submatrix (rows.trans (physicalPrefixInclusion hc)) id=1 →
    (∀ i : PhysicalPrefix (d+1) h, ∀ j, (U (physicalPrefixInclusion hc i) j).intDegree≤0) →
    (∀ i j, (G i j).intDegree≤0) →
    (∀ j, (fun i => U i j)∈rationalPencilKernel T'.toMatrix' D'.toMatrix' 0) →
    Q'.toMatrix'.map τ*U.map (parameterShift (1:K))*G=T'.toMatrix'.map τ*U →
    f≠0 → μ≠0 → U=vecMulVec (ρ ∘ p) f →
    ρ (X+C ε) • rationalRowShift G f=(RatFunc.X*RatFunc.C μ) • f →
    ∃ j : I,
      let q := (p j).natDegree
      h≤j.val.val ∧ P.x j.val=μ ∧ 2≤q ∧
      (∀ i, (p i).natDegree≤q) ∧ (∀ i, i.val.val<h → (p i).natDegree+2≤q) ∧
      (ρ ∘ p)∈rationalPencilKernel T'.toMatrix' D'.toMatrix' 0 ∧
      ρ (X+C (q:K)) • rationalRead D'.toMatrix' (ρ ∘ p)=
        RatFunc.C μ • rationalRead Q'.toMatrix' (parameterShiftVec I (1:K) (ρ ∘ p)) ∧
      ρ (X+C (q:K)) • rationalRowShift G f=(RatFunc.X*RatFunc.C μ) • f := by
  classical
  intro T₀ C₀ Y flat paid I W Q' D' T' τ ρ pivot regU regG pen trans fNZ μNZ outer scalar
  let flag := P.anchored_rows (e := 0) tri origin top
  have read := (P.weak_plateau_detection tri origin top hn hc cn flat paid le_rfl (hc.trans cn)).2.2
  have detect := P.prefixErrors_disjoint_restriction_of_head_read tri origin hc read
  have support := (P.anchored_supported_block_kernel tri origin top hn hc cn flat paid).2.2
  have pay (i : ℕ) (hi : h≤ i) (inb : i≤d+1) : rowKappa T₀ C₀ 0 i+g+1=i :=
    (P.weak_plateau_detection tri origin top hn hc cn flat paid hi inb).2.1
  have dense : rowKappa T₀ C₀ 0 c=rowKappa T₀ C₀ 0 h+2*g := by
    have a := pay h le_rfl (hc.trans cn)
    have b := pay c hc cn
    omega
  let Block := PhysicalInterval (d+1) h c
  let B : Matrix Block Block K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
  obtain ⟨fullB,_,comm⟩ := full_block_columns B (fun i => P.x i.val)
    (AnchoredRows.full_block P.x T₀ P.primitiveMatrix flag tri hn hc cn flat wide dense)
  obtain ⟨shift,prim,cap⟩ := physicalPrefix_errors_and_proper_clock_cap P.primitiveMatrix
    tri P.x P.W hc detect L U G regU regG pen trans
  have grow := physicalPrefix_full_block_proper_degree_two P.primitiveMatrix tri P.x P.W
    hc hn L detect support fullB comm U rows pivot regU cap pen
  let x := fun i : I => P.x i.val
  obtain ⟨_,unit0,_⟩ := proper_quadratic_leading_transfer x U G regG shift cap
    (fun a nz => by obtain ⟨j,_,proper,deg⟩ := grow a nz; exact ⟨j,proper,deg⟩)
  obtain ⟨k,kNZ⟩ : ∃ k, f k≠0 := by
    by_contra! no
    exact fNZ (funext no)
  let jH := physicalPrefixInclusion (n := d+1) hc
  let col : I → RatFunc K := fun j => U j k
  let hPivot := jH (rows k)
  have identity : col hPivot=1 := by
    have eq := congrArg (fun A : Matrix (Fin r) (Fin r) (RatFunc K) => A k k) pivot
    exact eq.trans (Matrix.one_apply_eq k)
  have colNZ : (Pi.single k (1:K) : Fin r → K)≠0 := by
    intro eq
    have bad := congrFun eq k
    rw [Pi.single_eq_same,Pi.zero_apply] at bad
    exact one_ne_zero bad
  obtain ⟨j,late,_,peak⟩ := grow (Pi.single k (1:K)) colNZ
  have cast : τ ∘ (Pi.single k (1:K))=Pi.single k 1 := by
    funext a
    by_cases eq : a=k
    · subst a; simp only [Function.comp_apply,Pi.single_eq_same,map_one]
    · simp only [Function.comp_apply,Pi.single_eq_of_ne eq,map_zero]
  rw [cast,Matrix.mulVecLin_apply,Matrix.mulVec_single_one] at peak
  have caps (i : I) : (col i).intDegree≤2 := by
    by_cases off : x i=0
    · exact ((mem_regularRationalRows _).mp (rational_zeroClock_rows_regular x U G regG unit0 shift i off) k).trans (by decide)
    · exact cap i off k
  have colProfile (i : I) : col i=f k*ρ (p i) := by
    have eq := congrArg (fun A : Matrix I (Fin r) (RatFunc K) => A i k) outer
    exact eq.trans (mul_comm _ _)
  obtain ⟨_,q2,every,head'⟩ := rational_polynomial_profile_degree_gap p col (f k) kNZ
    colProfile hPivot j 2 (by decide) identity peak caps
  have head (i : I) (hi : i.val.val<h) : (p i).natDegree+2≤(p j).natDegree :=
    head' i (regU ⟨i.val,i.property.1,hi⟩ k)
  let Q := Q'.toMatrix'
  let Tm := T'.toMatrix'
  let R := D'.toMatrix'
  obtain ⟨penP,cleared⟩ := rational_polynomial_outer_affine_profile Q Tm R U G p f μ ε
    fNZ outer pen trans scalar
  have chart : Q.mulVecLin=Q' := LinearMap.ext fun v => LinearMap.toMatrix'_mulVec _ v
  have kerQ : Q.mulVecLin.ker=W := by
    rw [chart,show Q'=L.toLinearMap.comp W.mkQ from rfl,
      LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr L.injective),Submodule.ker_mkQ]
  have sees (v : I → K) (hv : v∈Q.mulVecLin.ker) (off : ∀ i, v (jH i)=0) : v=0 := by
    have vW : v∈W := by rwa [← kerQ]
    exact Submodule.disjoint_def.mp detect _ vW (LinearMap.mem_ker.mpr (funext off))
  obtain ⟨clock,shiftEq⟩ := rational_scalar_clock_of_cleared_affine_profile Q Tm R x
    (physicalPrefix_reads_as_products P.primitiveMatrix P.x P.W L).2 jH sees p j q2
    (fun k => head _ k.property.2) μ ε μNZ penP cleared
  refine ⟨j,late,clock,q2,every,head,penP,?_,?_⟩
  · rw [← shiftEq]
    exact cleared
  · rw [← shiftEq]
    exact scalar

/-- At the paid unchanged terminal cut, all preceding allocations share the actual maximal degree and cleared scalar shift. -/
theorem ResidualBand.anchored_post_terminal_scalar_degree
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
        r=1 ∧
        (let A := shiftedChainPencil (t := t) Q' T' D' J
         finrank (RatFunc K) (A.map (algebraMap K[X] (RatFunc K))).mulVecLin.ker=1) ∧
        let ρ := algebraMap K[X] (RatFunc K)
        ∃ (p : I → K[X]) (f : Fin r → RatFunc K) (j : I) (μ : K),
          let q := (p j).natDegree
          h≤j.val.val ∧ P.x j.val=μ ∧ μ≠0 ∧ f≠0 ∧ 2≤q ∧
          U=vecMulVec (ρ ∘ p) f ∧
          (∀ i, (p i).natDegree≤q) ∧ (∀ i, i.val.val<h → (p i).natDegree+2≤q) ∧
          (∃ u : I → K[X], ∑ i, u i*p i=1) ∧
          (ρ ∘ p)∈rationalPencilKernel T'.toMatrix' D'.toMatrix' 0 ∧
          ρ (X+C (q:K)) • rationalRead D'.toMatrix' (ρ ∘ p)=
            RatFunc.C μ • rationalRead Q'.toMatrix' (parameterShiftVec I (1:K) (ρ ∘ p)) ∧
          ρ (X+C (q:K)) • rationalRowShift G f=(RatFunc.X*RatFunc.C μ) • f := by
  classical
  intro T₀ C₀ Y e b h c hc short cut I W D T H hdim t L Q' D' T' τ
  obtain ⟨J,ontoJ,split,r,U,G,rows,pos,full,unit,apart,pivot,regU,regG,pen,trans,chain,zero,sep,
      one,rankChain,p,f,_,_,_,_,_,_,μ,ε,_,_,fNZ,μNZ,outer,_,_,_,bezout,scalar⟩ :=
    P.anchored_post_terminal_primitive_polynomial_profile
      anchor origin units endUnit top tri large width short cut
  let flag := P.anchored_rows (e := 0) tri origin top
  have cn : c≤d+1 := cut ▸ (rowEnd_le (T := T₀) (Y := Y) (g+1))
  have endRank := P.first_deficient_terminal_rank_of_cut tri origin top cut
  obtain ⟨_,_,_,flat,_,_,_,_,_,_,_,_,_,paid,_⟩ :=
    flag.first_deficient_cuts_of_terminal_rank (by omega) endRank short
  have start : e g+1=h :=
    (P.first_deficient_block_of_terminal_rank tri origin top (by omega : 2≤g) short endRank).2.1
  change rowLevel T₀ Y 0 (e g+1)=rowLevel T₀ Y 0 (e (g+1)) at flat
  change rowIngress T₀ 0 (e g+1) (e (g+1))=g at paid
  rw [start,cut] at flat paid
  have hn : 0<h := by dsimp only [h]; omega
  have wide : c=h+2*g := by dsimp only [h,c]; omega
  obtain ⟨j,late,clock,q2,every,head,penP,cleared,shifted⟩ :=
    P.paid_full_terminal_scalar_degree_of_outer_profile origin top tri hn hc cn wide L U G rows p f μ ε
      flat paid.ge pivot regU regG pen trans fNZ μNZ outer scalar
  exact ⟨J,ontoJ,split,r,U,G,rows,pos,full,unit,apart,pivot,regU,regG,pen,trans,chain,zero,sep,
    one,rankChain,p,f,j,μ,late,clock,μNZ,fNZ,q2,outer,every,head,bezout,penP,cleared,shifted⟩

/-- The maximal proper terminal degree and the cleared monic shift
are obtained on that same plane at preceding head rank g−1. Both
no-deletion and late-pivot profiles use the same degree proof. -/
theorem ResidualBand.anchored_post_terminal_low_head_rank_scalar_degree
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
        r=1 ∧
        (let A := shiftedChainPencil (t := t) Q' T' D' J
         finrank (RatFunc K) (A.map (algebraMap K[X] (RatFunc K))).mulVecLin.ker=1) ∧
        let ρ := algebraMap K[X] (RatFunc K)
        ∃ (p : I → K[X]) (f : Fin r → RatFunc K) (j : I) (μ : K),
          let q := (p j).natDegree
          h≤j.val.val ∧ P.x j.val=μ ∧ μ≠0 ∧ f≠0 ∧ 2≤q ∧
          U=vecMulVec (ρ ∘ p) f ∧
          (∀ i, (p i).natDegree≤q) ∧ (∀ i, i.val.val<h → (p i).natDegree+2≤q) ∧
          (∃ u : I → K[X], ∑ i, u i*p i=1) ∧
          (ρ ∘ p)∈rationalPencilKernel T'.toMatrix' D'.toMatrix' 0 ∧
          ρ (X+C (q:K)) • rationalRead D'.toMatrix' (ρ ∘ p)=
            RatFunc.C μ • rationalRead Q'.toMatrix' (parameterShiftVec I (1:K) (ρ ∘ p)) ∧
          ρ (X+C (q:K)) • rationalRowShift G f=(RatFunc.X*RatFunc.C μ) • f := by
  intro T₀ C₀ Y e a b h c hc short cut _
  exact P.anchored_post_terminal_scalar_degree anchor origin units endUnit top tri large width short cut

/-- In the same shorter no-deletion plane, a proper terminal row
attains maximal polynomial degree, two above the head. The cleared
scalar recurrence has exactly this degree as its denominator shift,
and the quotient scalar is the clock at the chosen terminal row.
There is no cofactor or sample-retention assertion here. -/
theorem ResidualBand.anchored_post_terminal_no_deletion_scalar_degree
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
        r=1 ∧
        (let A := shiftedChainPencil (t := t) Q' T' D' J
         finrank (RatFunc K) (A.map (algebraMap K[X] (RatFunc K))).mulVecLin.ker=1) ∧
        let ρ := algebraMap K[X] (RatFunc K)
        ∃ (p : I → K[X]) (f : Fin r → RatFunc K) (j : I) (μ : K),
          let q := (p j).natDegree
          h≤j.val.val ∧ P.x j.val=μ ∧ μ≠0 ∧ f≠0 ∧ 2≤q ∧
          U=vecMulVec (ρ ∘ p) f ∧
          (∀ i, (p i).natDegree≤q) ∧ (∀ i, i.val.val<h → (p i).natDegree+2≤q) ∧
          (∃ u : I → K[X], ∑ i, u i*p i=1) ∧
          (ρ ∘ p)∈rationalPencilKernel T'.toMatrix' D'.toMatrix' 0 ∧
          ρ (X+C (q:K)) • rationalRead D'.toMatrix' (ρ ∘ p)=
            RatFunc.C μ • rationalRead Q'.toMatrix' (parameterShiftVec I (1:K) (ρ ∘ p)) ∧
          ρ (X+C (q:K)) • rationalRowShift G f=(RatFunc.X*RatFunc.C μ) • f := by
  intro T₀ C₀ Y e b h c hc short cut rankB I W D T H hdim t L Q' D' T' τ
  have rankA := P.anchored_post_terminal_head_rank_if_no_deletion origin top tri (by omega) short cut rankB
  obtain ⟨J,ontoJ,split,r,U,G,rows,pos,full,unit,apart,pivot,regU,regG,pen,trans,chain,zero,sep,rest⟩ :=
    P.anchored_post_terminal_low_head_rank_scalar_degree anchor origin units endUnit top tri large width short cut rankA
  exact ⟨J,ontoJ,split,r,U,G,rows,pos,full,unit,apart,pivot,regU,regG,pen,trans,chain,zero rankB,sep,rest⟩

end RKResearch.Certified.Graded.Chronological
