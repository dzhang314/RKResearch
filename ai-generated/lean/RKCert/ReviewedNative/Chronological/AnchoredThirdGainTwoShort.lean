module

public import RKCert.ReviewedNative.Chronological.AnchoredTwoShortDenominator
public import RKCert.ReviewedNative.Chronological.AnchoredThirdGainScalarExit
import Lean.Elab.Tactic.Omega

public section

/-! # The exact grade-eighteen two-supported-short allocation -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module Polynomial Reverse

set_option maxHeartbeats 3100000

/-- The actual paid 3+3 cut is impossible. Its guarded profile
uses the old supported geometry with the tighter width, and the
seventeen-input exit uses its literal two blocks. -/
theorem ResidualBand.anchored_third_gain_two_short_no_bank
    {K : Type*} [Field K] [IsAlgClosed K] (P : ResidualBand K 17 2)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ j : ℕ, 0<j → j≤34 → (j:K)≠0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C₀ ⊓ annih P.W
    rowLevel T₀ Y 0 7=rowLevel T₀ Y 0 10 → rowLevel T₀ Y 0 11=rowLevel T₀ Y 0 14 →
    2≤rowIngress T₀ 0 7 10 → 2≤rowIngress T₀ 0 11 14 → False := by
  classical
  intro T₀ C₀ Y flat₁ flat₂ paid₁ paid₂
  let ab : 7≤10 := by decide
  let bp : 10≤11 := by decide
  let pc : 11≤14 := by decide
  let bc : 10≤14 := bp.trans pc
  let ac : 7≤14 := ab.trans bc
  let last : 14≤18 := by decide
  let I := PhysicalPrefix 18 14
  let M := P.primitiveMatrix
  let W := prefixErrors P.W 14
  let D := prefixPrimitive M P.W 14
  let T := prefixClock P.x P.W 14
  let H : Submodule K (I → K) := D.ker ⊓ T.ker
  let L := (Module.finBasis K ((I → K) ⧸ W)).equivFun
  have u17 (j : ℕ) (j₀ : 0<j) (jb : j≤17) : (j:K)≠0 := units j j₀ (by omega)
  have read := (P.weak_plateau_detection tri origin top (by decide : 0<7) ab
    (bc.trans last) flat₁ paid₁ (le_rfl : 7≤7) (ac.trans last)).2.2
  have seen (w : Fin 18 → K) (hw : w∈P.W) (hide : ∀ i : Fin 18, i.val<7 → w i=0) : w=0 := by
    apply read w hw
    intro v hv
    rw [row_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases ia : i.val<7
    · have vanish : M.mulVecLin w i=0 := by
        change ∑ j, P.B i j*w j=0
        exact Finset.sum_eq_zero fun j _ => by
          by_cases ja : j.val<7
          · rw [hide j ja,mul_zero]
          · rw [tri i j (ia.trans_le (Nat.le_of_not_gt ja)),zero_mul]
      rw [vanish,mul_zero]
    · rw [mem_rowPrefix.mp hv.1 i ia,zero_mul]
  have ⟨_,dimD,tail⟩ := P.anchored_supported_block_kernel tri origin top
    (by decide : 0<11) pc last flat₂ paid₂
  have stable := (P.anchored_supported_terminal_clock_kernel tri origin top anchor u17
    (by decide : 0<11) pc last flat₂ paid₂).1
  have hidden (z : I → K) (hz : z∈H) (i : I) (hi : i.val.val<7) : z i=0 :=
    congrFun (tail z hz.1) ⟨i.val,i.property.1,hi.trans_le (by decide : 7≤11)⟩
  obtain ⟨_,_,_,U,G,inj,unit,_,pencil,moving,_,_,_,_⟩ :=
    P.anchored_two_short_scalar_chain_of_width_charge anchor origin u17 top tri
      (by decide) (by decide : 0<7) ab bp pc last (by decide) (Or.inr (by decide)) (by decide) (by decide)
      flat₁ flat₂ paid₁ paid₂
  obtain ⟨into,_,_,half0,prev⟩ := P.anchored_supported_short_guarded_zero_image
    tri origin top anchor u17 (by decide : 0<7) ab bp pc last (by decide) (by decide)
    L U G inj unit flat₁ flat₂ paid₁ paid₂ pencil moving
  have half : finrank K H≤1 := by
    change 2*finrank K H≤2 at half0
    omega
  have pred (a : K) (aNZ : a≠0) (u z : I → K) (hz : z∈H)
      (pr : T u=a • D u) (st : T u=W.mkQ z) : z=0 ∧ ∀ i : I, i.val.val<7 → u i=0 := by
    obtain ⟨zero,head⟩ := prev a aNZ u z (into hz) pr st
    exact ⟨zero,fun i hi => congrFun head ⟨i.val,i.property.1,hi⟩⟩
  obtain ⟨J,onto,split,r,e,_,j,v,_,pen,_,bezout,_,deg,rNZ,mem,line,final,rBez,rDeg,q₂,gap,
    _,_,_,μ,μ₀,_,_,scalar⟩ :=
    P.anchored_two_short_polynomial_denominator_of_width_charge anchor origin u17 top tri
      (by decide) (by decide : 0<7) ab bp pc last (by decide) (Or.inr (by decide)) (by decide) (by decide)
      flat₁ flat₂ paid₁ paid₂
  exact P.anchored_third_gain_scalar_profile_no_bank anchor origin units top tri (by decide : 0<7)
    ac seen L dimD half stable hidden pred J onto split r e j v μ μ₀ q₂ deg gap bezout pen scalar
    rNZ rDeg rBez (LinearMap.mem_ker.mp mem) line final

end RKResearch.Certified.Graded.Chronological
