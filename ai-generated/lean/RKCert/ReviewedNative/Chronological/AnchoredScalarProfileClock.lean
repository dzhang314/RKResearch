module

public import RKCert.ReviewedNative.Chronological.AnchoredTerminalClockCap
public import RKCert.ReviewedNative.Chronological.RationalScalarClockDenominator
public import RKCert.ReviewedNative.Chronological.RationalScalarNumerator
import Lean.Elab.Tactic.Omega

public section

/-! # Shared scalar numerator and denominator in physical prefix coordinates -/

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix Polynomial Reverse

set_option maxHeartbeats 2600000

/-- Read a scalar numerator proof in the literal physical quotient
coordinates. The zero-image and finite-predecessor hypotheses stay
on the same physical space, not as extra matrix assumptions. -/
theorem physicalPrefix_scalar_numerator_of_zero_image
    {K κ : Type*} [Field K] [IsAlgClosed K] [Fintype κ] [DecidableEq κ] {n c : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (clk : Fin n → K) (W₀ : Submodule K (Fin n → K))
    (L : ((PhysicalPrefix n c → K) ⧸ prefixErrors W₀ c) ≃ₗ[K] (κ → K)) :
    let I := PhysicalPrefix n c
    let W := prefixErrors W₀ c
    let Q' := L.toLinearMap.comp W.mkQ
    let B' := prefixPrimitive M W₀ c
    let T' := prefixClock clk W₀ c
    let D' := L.toLinearMap.comp B'
    let C' := L.toLinearMap.comp T'
    let Q := Q'.toMatrix'
    let D := D'.toMatrix'
    let T := C'.toMatrix'
    let H := B'.ker ⊓ T'.ker
    ∀ Z : Submodule K (I → K), Disjoint B'.ker W →
    Z.map (M.submatrix (Subtype.val : I → Fin n) Subtype.val).mulVecLin=H →
    H≤Z → Z≤T'.ker →
    (∀ (a : K), a≠0 → ∀ (u z : I → K), z∈Z →
      T' u=a • B' u → T' u=W.mkQ z → z=0) →
    ∀ (r e : I → K[X]) (q : ℕ), (∀ i, (r i).natDegree≤q) →
    (∀ k : ℕ, 0<k → k≤q+2 → (k:K)≠0) →
    (∑ i, e i*r i)=1 →
    ∀ m : RatFunc K, m≠0 →
    let u := algebraMap K[X] (RatFunc K) ∘ r
    u∈rationalPencilKernel T D 0 →
    m • rationalRead Q (parameterShiftVec I (1:K) u)=rationalRead T u →
    m.num∣X := by
  classical
  intro I W Q' B' T' D' C' Q D T H Z detect zImage hZ zClock noPred r e q maximal units bezout m mNZ u pencil transfer
  let P' : Matrix I I K := M.submatrix Subtype.val Subtype.val
  have bDef : Q*P'=D := (physicalPrefix_reads_as_products M clk W₀ L).1
  have qr : Q.mulVecLin=Q' := LinearMap.ext fun v => LinearMap.toMatrix'_mulVec _ v
  have dr : D.mulVecLin=D' := LinearMap.ext fun v => LinearMap.toMatrix'_mulVec _ v
  have tr' : T.mulVecLin=C' := LinearMap.ext fun v => LinearMap.toMatrix'_mulVec _ v
  have zeroL : L.toLinearMap.ker=⊥ := LinearMap.ker_eq_bot.mpr L.injective
  have dq : D.mulVecLin.ker=B'.ker := by rw [dr,show D'=L.toLinearMap.comp B' from rfl,
    LinearMap.ker_comp_of_ker_eq_bot _ zeroL]
  have tq : T.mulVecLin.ker=T'.ker := by rw [tr',show C'=L.toLinearMap.comp T' from rfl,
    LinearMap.ker_comp_of_ker_eq_bot _ zeroL]
  have qq : Q.mulVecLin.ker=W := by rw [qr,show Q'=L.toLinearMap.comp W.mkQ from rfl,
    LinearMap.ker_comp_of_ker_eq_bot _ zeroL,Submodule.ker_mkQ]
  have visible : Disjoint D.mulVecLin.ker Q.mulVecLin.ker := by
    rw [dq,qq]
    exact detect
  have img : Z.map P'.mulVecLin=D.mulVecLin.ker⊓T.mulVecLin.ker := by
    rwa [dq,tq]
  have sub : D.mulVecLin.ker⊓T.mulVecLin.ker≤Z := by rwa [dq,tq]
  have zc : Z≤T.mulVecLin.ker := by rwa [tq]
  apply rational_scalar_numerator_dvd_X_of_zero_image Q T D P' bDef visible Z img sub zc
    ?_ r e q maximal units bezout m mNZ pencil transfer
  intro n nz u z zZ pEq tEq
  rw [tr',dr,show C'=L.toLinearMap.comp T' from rfl,show D'=L.toLinearMap.comp B' from rfl,
    LinearMap.comp_apply,LinearMap.comp_apply] at pEq
  rw [tr',qr,show C'=L.toLinearMap.comp T' from rfl,show Q'=L.toLinearMap.comp W.mkQ from rfl,
    LinearMap.comp_apply,LinearMap.comp_apply] at tEq
  have pp : T' u=n • B' u := by apply L.injective; rwa [map_smul]
  exact noPred n nz u z zZ pp (L.injective tEq)

/-- Determine the actual scalar denominator using the proper
peak and the two lost degrees on the physically detecting head. -/
theorem physicalPrefix_scalar_clock_denominator_of_numerator_X
    {K κ : Type*} [Field K] [Fintype κ] [DecidableEq κ] {n a c : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (clk : Fin n → K) (W₀ : Submodule K (Fin n → K))
    (ac : a≤c) (detect : Disjoint (prefixErrors W₀ c) (physicalPrefixRestriction ac).ker)
    (L : ((PhysicalPrefix n c → K) ⧸ prefixErrors W₀ c) ≃ₗ[K] (κ → K)) :
    let I := PhysicalPrefix n c
    let W := prefixErrors W₀ c
    let Q := (L.toLinearMap.comp W.mkQ).toMatrix'
    let D := (L.toLinearMap.comp (prefixPrimitive M W₀ c)).toMatrix'
    let T := (L.toLinearMap.comp (prefixClock clk W₀ c)).toMatrix'
    let τ := algebraMap K[X] (RatFunc K)
    ∀ (r : I → K[X]) (k : I), clk k.val≠0 → 2≤(r k).natDegree → ((r k).natDegree:K)≠0 →
    (∀ i : I, i.val.val<a → (r i).natDegree+2≤(r k).natDegree) →
    ∀ m : RatFunc K, m≠0 → m.num∣X →
    let u := τ ∘ r
    u∈rationalPencilKernel T D 0 →
    m • rationalRead Q (parameterShiftVec I (1:K) u)=rationalRead T u →
    m.denom=X+C ((r k).natDegree:K) ∧ m.num=C (clk k.val)*X ∧
      τ (X+C ((r k).natDegree:K)) • rationalRead D u=
        RatFunc.C (clk k.val) • rationalRead Q (parameterShiftVec I (1:K) u) := by
  classical
  intro I W Q D T τ r k kProper q₂ qCast headGap m mNZ num u pencil transfer
  let f := physicalPrefixInclusion (n := n) ac
  let x (i : I) := clk i.val
  have qRead : Q.mulVecLin=L.toLinearMap.comp W.mkQ :=
    LinearMap.ext fun v => LinearMap.toMatrix'_mulVec _ v
  have qKer : Q.mulVecLin.ker=W := by
    rw [qRead,LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr L.injective),Submodule.ker_mkQ]
  have see (w : I → K) (hw : w∈Q.mulVecLin.ker) (h0 : ∀ i, w (f i)=0) : w=0 := by
    have hw' : w∈W := qKer ▸ hw
    exact Submodule.disjoint_def.mp detect _ hw' (LinearMap.mem_ker.mpr (funext h0))
  have clock : Q*diagonal x=T := (physicalPrefix_reads_as_products M clk W₀ L).2
  have hgap (i : PhysicalPrefix n a) : (r (f i)).natDegree+2≤(r k).natDegree :=
    headGap (f i) i.property.2
  exact rational_scalar_clock_denominator_of_numerator_X Q T D x clock f see r k kProper
    q₂ qCast hgap m mNZ num pencil transfer

end RKResearch.Certified.Graded.Chronological
