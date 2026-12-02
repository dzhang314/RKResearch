module

public import ERK12WidthEighteenEigenLiteralTail
public import ERKFoldedEigenThirdScalar

@[expose] public section

/-! # The true third retained coordinate gives the four exact scalar rows -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse FiniteRootedTree Module
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- The normalized configuration at the physical third-last retained
stage, for any nonzero scale. In particular normalization never
requires that the third discrepancy or third weight be nonzero. -/
theorem eigen_literal_third_scaled_rows
    {B : Matrix (Fin 17) (Fin 17) K} {w : Fin 17→K}
    (st : ∀ i j,i≤j → B i j=0) (data : EigenLiteralTailData B w)
    (s : K) (sn : s≠0) :
    let j := eigenRetainedLast
    let p := eigenRetainedSecond
    let i := eigenRetainedThird
    let y := reflectedClock B j
    FoldedEigenThirdRows (eigenRetainedRatio B) (reflectedClock B i/y)
      (w i/s) (firstSeed B w i/(s*y)) (B j i*w j/(s*y)) (B p i*w p/(s*y)) := by
  let j := eigenRetainedLast
  let p := eigenRetainedSecond
  let i := eigenRetainedThird
  let Y := reflectedClock B
  let y := Y j
  let z := Y p
  let c := Y i
  let d := firstSeed B w
  let l := eigenRetainedRatio B
  let Tj := B j i*w j
  let Tp := B p i*w p
  let ν := c/y
  let m := w i/s
  let k := d i/(s*y)
  let α := Tj/(s*y)
  let β := Tp/(s*y)
  change FoldedEigenThirdRows l ν m k α β
  have yn : y≠0 := data.lastClock
  have syn : s*y≠0 := mul_ne_zero sn yn
  have zy : z=l*y := (div_mul_cancel₀ z yn).symm
  have cy : c=ν*y := (div_mul_cancel₀ c yn).symm
  have wi : w i=m*s := (div_mul_cancel₀ (w i) sn).symm
  have di : d i=k*(s*y) := (div_mul_cancel₀ (d i) syn).symm
  have tj : Tj=α*(s*y) := (div_mul_cancel₀ Tj syn).symm
  have tp : Tp=β*(s*y) := (div_mul_cancel₀ Tp syn).symm
  have r0 : d i=Tj+Tp-w i*c := by
    have e := first_seed_at B w i
    rw [strict_transpose_at_third_last (n:=14) st] at e
    exact e
  have r1 : 2*(Tj*y+Tp*z)-w i*c^2=y*d i := by
    have e : reflectedStageRow B w 1 i=y*d i := congrFun data.reflectedOne i
    rw [reflected_row_at,strict_transpose_at_third_last (n:=14) st] at e
    change ((1+1:ℕ):K)*(B j i*(w j*y^1)+B p i*(w p*z^1))-w i*c^(1+1)=y*d i at e
    norm_num only [Nat.reduceAdd,Nat.cast_ofNat,pow_one] at e
    dsimp only [Tj,Tp]
    linear_combination e
  have r2 : (l-2)*(3*(Tj*y^2+Tp*z^2)-w i*c^3)=
      y*((l-2)*y-(l-1)*(c-y))*d i := by
    have e := data.reflectedTwo i
    change (l-2)*reflectedStageRow B w 2 i=y*((l-2)*y-(l-1)*(c-y))*d i at e
    rw [reflected_row_at,strict_transpose_at_third_last (n:=14) st] at e
    change (l-2)*(((2+1:ℕ):K)*(B j i*(w j*y^2)+B p i*(w p*z^2))-w i*c^(2+1))=
      y*((l-2)*y-(l-1)*(c-y))*d i at e
    norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at e
    dsimp only [Tj,Tp]
    linear_combination e
  have adv : (l-2)*(-Tj*y+Tp*y*l*(l-2))= -(c-y)*d i := by
    have e := data.advance i
    change (l-2)*mat B.transpose d i= -(c-y)*d i at e
    rw [strict_transpose_at_third_last (n:=14) st] at e
    change (l-2)*(B j i*d j+B p i*d p)= -(c-y)*d i at e
    have dj : d j= -(w j*y) := data.lastSeed
    have dp : d p=w p*y*l*(l-2) := data.secondSeed
    rw [dj,dp] at e
    dsimp only [Tj,Tp]
    linear_combination e
  refine ⟨?_,?_,?_,?_⟩
  · apply mul_right_cancel₀ syn
    rw [di,tj,tp,wi,cy] at r0
    linear_combination -r0
  · apply mul_right_cancel₀ (mul_ne_zero sn (pow_ne_zero 2 yn))
    rw [di,tj,tp,wi,cy,zy] at r1
    linear_combination r1
  · apply mul_right_cancel₀ (mul_ne_zero sn (pow_ne_zero 3 yn))
    rw [di,tj,tp,wi,cy,zy] at r2
    linear_combination r2
  · apply mul_right_cancel₀ (mul_ne_zero sn (pow_ne_zero 2 yn))
    rw [di,tj,tp,cy] at adv
    linear_combination adv

#print axioms eigen_literal_third_scaled_rows

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
