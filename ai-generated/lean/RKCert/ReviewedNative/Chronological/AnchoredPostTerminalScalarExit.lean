module

public import RKCert.ReviewedNative.Chronological.AnchoredFirstDeficientScalarExit
public import RKCert.ReviewedNative.Chronological.AnchoredCompensatedCofactor
import RKCert.ReviewedNative.Chronological.AnchoredSupportedStableTransfer
import Mathlib.Algebra.Polynomial.AlgebraMap
import Lean.Elab.Tactic.Omega

public section

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module Polynomial Reverse

set_option maxHeartbeats 2200000

/-- A paid terminal plateau at any literal cut within the cofactor
budget uses the same scalar suffix. In particular, this does not
require the nominal cut or even a full-width terminal block: the
half-dead bound and the actual scalar profile are explicit. -/
theorem ResidualBand.anchored_paid_terminal_no_bank_of_scalar_profile
    {K κ η : Type*} [Field K] [Fintype κ] [Fintype η] [DecidableEq κ] [DecidableEq η] {d g h c : ℕ}
    (P : ResidualBand K d g) (anchor : P.x 0=0)
    (origin : ∀ w∈P.W, w 0=0) (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0)
    (top : P.TopPaid) (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (h₀ : 0<h) (hc : h≤c) (cn : c≤d+1)
    (mg : g+1≤d) (terminalBudget : c+g*g≤d+2)
    (G : (PhysicalPrefix (d+1) c → K) →ₗ[K] (η → K))
    (ontoG : Function.Surjective G)
    (L : ((PhysicalPrefix (d+1) c → K) ⧸ prefixErrors P.W c) ≃ₗ[K] (κ → K)) :
    let S := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C₀ ⊓ annih P.W
    rowLevel S Y 0 h=rowLevel S Y 0 c → g≤rowIngress S 0 h c →
    let I := PhysicalPrefix (d+1) c
    let W := prefixErrors P.W c
    let D := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    let H := D.ker ⊓ T.ker
    2*finrank K H≤g → IsCompl G.ker H →
    ((∀ k : ℕ, 0<k → k≤2*d → (k:K)≠0) ∨ 4≤g ∨ 0<finrank K H) →
    let t := g-finrank K H
    let Q' := L.toLinearMap.comp W.mkQ
    let D' := L.toLinearMap.comp D
    let T' := L.toLinearMap.comp T
    let A := shiftedChainPencil (t := t) Q' T' D' G
    let τ := algebraMap K[X] (RatFunc K)
    ∀ (r u : I → K[X]) (j : I) (v : (Fin (t+1) × I) → RatFunc K) (μ : K),
      let q := (r j).natDegree
      let p : I → K[X] := fun i => (r i).comp (X+C (t:K))
      μ≠0 → 2≤q →
      (∀ i, (r i).natDegree≤q) → (∀ i, i.val.val<h → (r i).natDegree+2≤q) →
      (∑ i, u i*r i)=1 → (τ ∘ r)∈rationalPencilKernel T'.toMatrix' D'.toMatrix' 0 →
      τ (X+C (q:K)) • rationalRead D'.toMatrix' (τ ∘ r)=
        RatFunc.C μ • rationalRead Q'.toMatrix' (parameterShiftVec I (1:K) (τ ∘ r)) →
      (A.map τ).mulVecLin v=0 → (∀ w∈(A.map τ).mulVecLin.ker, ∃ a : RatFunc K, w=a • v) →
      (∀ i, v (Fin.last t,i)=τ (p i)/τ (p j)) → False := by
  classical
  intro S C₀ Y flat paid I W D T H half split policy t Q' D' T' A τ
    r u j v μ q p μ₀ q₂ deg head bezout pen scalar vker line profile
  have c₀ := h₀.trans_le hc
  obtain ⟨_,dimD,hidden⟩ := P.anchored_supported_block_kernel tri origin top h₀ hc cn flat paid
  have stable := (P.anchored_supported_terminal_clock_kernel tri origin top anchor units
    h₀ hc cn flat paid).1
  have read := (P.weak_plateau_detection tri origin top h₀ hc cn flat paid
    le_rfl (hc.trans cn)).2.2
  have hiddenH (z : I → K) (hz : z∈H) (i : I) (ih : i.val.val<h) : z i=0 :=
    congrFun (hidden z hz.1) (⟨i.val,i.property.1,ih⟩ : PhysicalPrefix (d+1) h)
  have seen : ∀ w∈P.W, (∀ i : Fin (d+1), i.val<h → w i=0) → w=0 := by
    intro w hw cut
    let f : (Fin (d+1) → K) →ₗ[K] (PhysicalPrefix (d+1) (d+1) → K) :=
      LinearMap.funLeft K K Subtype.val
    have det := P.prefixErrors_disjoint_restriction_of_head_read tri origin (hc.trans cn) read
    have zero : f w=0 := Submodule.disjoint_def.mp det _ ⟨w,hw,rfl⟩
      (LinearMap.mem_ker.mpr (funext fun i => cut i.val i.property.2))
    funext i
    by_cases first : i=0
    · exact first ▸ origin w hw
    · exact congrFun zero ⟨i,Nat.pos_of_ne_zero (fun eq => first (Fin.ext eq)),i.isLt⟩
  obtain ⟨rank,_,lead⟩ := P.anchored_guarded_endpoint_charges_of_clock_subspace (loss := 0)
    anchor origin units top tri c₀ cn G L dimD D.ker le_rfl stable (by rw [dimD,add_zero]) split
  have hi : t≤finrank K (affineLeading A shiftedChainVariableRows).mulVecLin.ker := by
    simpa only [Nat.sub_zero] using lead
  let hdim := finrank K H
  have small : hdim≤g := by change 2*hdim≤g at half; omega
  have endT : t+hdim=g := Nat.sub_add_cancel small
  have tp : 0<t := by change 2*hdim≤g at half; omega
  have dimη : Fintype.card η=hdim := by
    have a := G.ker.finrank_sup_add_finrank_inf_eq H
    have b := G.finrank_range_add_finrank_ker
    rw [split.sup_eq_top,split.inf_eq_bot,finrank_top,finrank_bot,add_zero] at a
    rw [LinearMap.range_eq_top.mpr ontoG,finrank_top,finrank_fintype_fun_eq_card] at b
    change finrank K (I → K)=finrank K G.ker+hdim at a
    change Fintype.card η+finrank K G.ker=finrank K (I → K) at b
    exact Nat.add_right_cancel ((b.trans a).trans (Nat.add_comm _ _))
  have ends : t+Fintype.card η=g := by rwa [dimη]
  have ontoT' : Function.Surjective T' :=
    L.surjective.comp (P.prefix_clock_onto anchor origin (fun k => units _ (by omega) (by omega)) c)
  have dimT : finrank K T'.ker=g := by
    have a := T'.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr ontoT',finrank_top,finrank_fintype_fun_eq_card,
      finrank_fintype_fun_eq_card] at a
    omega
  let F := G.domRestrict T'.ker
  have kerF : finrank K F.ker=finrank K (T'.ker ⊓ G.ker : Submodule K (I → K)) := by
    change finrank K (G.domRestrict T'.ker).ker=_
    rw [LinearMap.ker_domRestrict,(T'.ker.equivSubtypeMap (G.ker.comap T'.ker.subtype)).finrank_eq,
      Submodule.map_comap_subtype,inf_comm]
  have zero : t≤finrank K (T'.ker ⊓ G.ker : Submodule K (I → K)) := by
    have a := F.finrank_range_add_finrank_ker
    rw [kerF,dimT] at a
    have s := Submodule.finrank_le F.range
    rw [finrank_fintype_fun_eq_card,dimη] at s
    omega
  have ph : Fintype.card I=c-1 := physical_block_card c₀ cn
  have pNZ : p j≠0 := by
    apply comp_X_add_C_ne_zero_iff.mpr
    intro z
    change (r j).natDegree≥2 at q₂
    rw [z,natDegree_zero] at q₂
    omega
  have qShift : (p j).natDegree=q := by
    change ((r j).comp (X+C (t:K))).natDegree=(r j).natDegree
    rw [natDegree_comp,natDegree_X_add_C,mul_one]
  let u' : I → K[X] := fun i => (u i).comp (X+C (t:K))
  have bezout' : (∑ i, u' i*p i)=1 := by
    simpa only [u',p,sum_comp,mul_comp,one_comp] using
      congrArg (fun z : K[X] => z.comp (X+C (t:K))) bezout
  have budget (bad : Finset K) (off : 0∉bad)
      (high : ∀ a∈bad, 2≤finrank K (A.map (evalRingHom a)).mulVecLin.ker) :
      q+bad.card+5≤d ∧ q+bad.card+2*g+hdim*(g-1)≤d+1 := by
    have a := shiftedChainPencil_scalar_cofactor_compensated_budget
      Q' T' D' G (L.surjective.comp W.mkQ_surjective) ontoG rank tp ends zero hi
      bad v p u' j off high pNZ vker line profile bezout'
    rw [qShift,dimη,ph] at a
    change q+bad.card+2*g+hdim*(g-1)≤c-1+g*g at a
    exact ⟨by omega,by omega⟩
  obtain ⟨R,size,edge⟩ := P.anchored_retained_scalar_edges_of_sample_budget anchor origin units top
    tri large (m := d) le_rfl mg hc seen G L split hiddenH half policy r q μ μ₀ q₂
    ⟨u,bezout⟩ pen scalar budget
  exact P.retained_scalar_suffix_contradiction anchor origin units top tri h₀ hc cn le_rfl seen r μ R
    μ₀ q₂ size deg head edge

/-- With one fewer paid physical sample but the unchanged terminal
cuts, the same primitive scalar profile still forces a contradiction
at `g≥3`. The final-state cofactor pivot pays the missing sample.
This assumes the actual whole-kernel profile and does not construct
it or close the other three-slack allocations. -/
theorem ResidualBand.anchored_post_terminal_debit_no_bank_of_scalar_profile
    {K κ η : Type*} [Field K] [Fintype κ] [Fintype η] [DecidableEq κ] [DecidableEq η] {d g : ℕ}
    (P : ResidualBand K d g) (anchor : P.x 0=0)
    (origin : ∀ w∈P.W, w 0=0) (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0)
    (top : P.TopPaid) (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (width : d+2=2*g*g+5*g)
    (G : (PhysicalPrefix (d+1) (g*g+5*g) → K) →ₗ[K] (η → K))
    (ontoG : Function.Surjective G)
    (L : ((PhysicalPrefix (d+1) (g*g+5*g) → K) ⧸ prefixErrors P.W (g*g+5*g)) ≃ₗ[K] (κ → K)) :
    let h := g*g+3*g
    let c := g*g+5*g
    let S := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C₀ ⊓ annih P.W
    rowLevel S Y 0 h=rowLevel S Y 0 c → g≤rowIngress S 0 h c →
    let I := PhysicalPrefix (d+1) c
    let W := prefixErrors P.W c
    let D := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    let H := D.ker ⊓ T.ker
    2*finrank K H≤g → IsCompl G.ker H →
    ((∀ k : ℕ, 0<k → k≤2*d → (k:K)≠0) ∨ 4≤g ∨ 0<finrank K H) →
    let t := g-finrank K H
    let Q' := L.toLinearMap.comp W.mkQ
    let D' := L.toLinearMap.comp D
    let T' := L.toLinearMap.comp T
    let A := shiftedChainPencil (t := t) Q' T' D' G
    let τ := algebraMap K[X] (RatFunc K)
    ∀ (r u : I → K[X]) (j : I) (v : (Fin (t+1) × I) → RatFunc K) (μ : K),
      let q := (r j).natDegree
      let p : I → K[X] := fun i => (r i).comp (X+C (t:K))
      μ≠0 → 2≤q →
      (∀ i, (r i).natDegree≤q) → (∀ i, i.val.val<h → (r i).natDegree+2≤q) →
      (∑ i, u i*r i)=1 → (τ ∘ r)∈rationalPencilKernel T'.toMatrix' D'.toMatrix' 0 →
      τ (X+C (q:K)) • rationalRead D'.toMatrix' (τ ∘ r)=
        RatFunc.C μ • rationalRead Q'.toMatrix' (parameterShiftVec I (1:K) (τ ∘ r)) →
      (A.map τ).mulVecLin v=0 → (∀ w∈(A.map τ).mulVecLin.ker, ∃ a : RatFunc K, w=a • v) →
      (∀ i, v (Fin.last t,i)=τ (p i)/τ (p j)) → False := by
  intro h c S C₀ Y flat paid
  have qg : g≤g*g := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right g (by omega : 1≤g)
  rw [Nat.mul_assoc,Nat.two_mul] at width
  have h₀ : 0<h := by dsimp only [h]; omega
  have hc : h≤c := by dsimp only [h,c]; omega
  have cn : c≤d+1 := by dsimp only [c]; omega
  have mg : g+1≤d := by omega
  have budget : c+g*g≤d+2 := by dsimp only [c]; omega
  exact P.anchored_paid_terminal_no_bank_of_scalar_profile anchor origin units top tri large
    h₀ hc cn mg budget G ontoG L flat paid

end RKResearch.Certified.Graded.Chronological
