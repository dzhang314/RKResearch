module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2CubicLift
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! The existing cubic wedge quotient, with the signs of the two
actual normalized columns. The orthogonality is proved by canceling
the nonzero cubic in R[X], before evaluating at any point. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
open Polynomial SmallProjectiveCubicCut ArchiveQ0
open ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ConstantColumns ArchiveQ0.ExteriorPencil.ReducedDeck
open VerticalCenter2Model VerticalCenter2Cross
open IntegerPolyRootReplay.QuadraticAffine
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (scale)
open _root_.RKResearch.Certified.PolynomialFourColumnGuard

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Pair order ab, ac, bc, with the stock contractCross signs. -/
def clockWedgeQ (f : Base→+*R) (g : R) (i : Fin 3) : R :=
  semRead f g (wedgeQuotient i)

/-- Z₂ has the positive side scale and Z₃ the negative one. -/
def clockWedgeScale (g : R) : R := -((64:R)*g^4)^2

private theorem read_int_map (h : R→+*S) (d : IntegerPolyRootReplay.ZP) (x : R) :
    h (IntegerPolyRootReplay.eval d x)=IntegerPolyRootReplay.eval d (h x) := by
  induction d with
  | nil => exact map_zero h
  | cons a d ih => simp only [IntegerPolyRootReplay.eval,map_add,map_mul,map_intCast,ih]

theorem clock_wedge_q_map (h : R→+*S) (f : Base→+*R) (g : R) (i : Fin 3) :
    h (clockWedgeQ f g i)=clockWedgeQ (h.comp f) (h g) i := by
  simp only [clockWedgeQ,semRead,map_add,map_mul,read_int_map,RingHom.comp_apply]

theorem contract_cross_map (h : R→+*S) (p : Segre.Col R) (q : Fin 3→R) :
    h (contractCross p q)=contractCross (mapColumn h p) (fun i=>h (q i)) := by
  simp only [contractCross,mapColumn,map_add,map_sub,map_mul]

private theorem cross_scale_two (x y : R) (p q : Segre.Col R) (i : Fin 3) :
    cross (scale x p) (scale y q) i=(x*y)*cross p q i := by
  fin_cases i <;> simp [cross,scale] <;> ring

private theorem contract_scale_left (t : R) (p : Segre.Col R) (q : Fin 3→R) :
    contractCross (scale t p) q=t*contractCross p q := by
  simp only [contractCross,scale]
  ring

theorem literal_normalized_wedge_factor (f : Base→+*R) (g : R) (i : Fin 3) :
    cross (normalized g (f baseOpening) (2:R) 2) (normalized g (f baseOpening) (2:R) 3) i=
      centerTwoCubic (f baseOpening) g*(clockWedgeScale g*clockWedgeQ f g i) := by
  rw [normalized_two_scale,normalized_three_scale,cross_scale_two,actual_cross_factor]
  simp only [clockWedgeScale,clockWedgeQ]
  ring

/-- No cubic value is canceled at its root. Only the nonzero formal
polynomial with leading coefficient 840 is canceled. -/
theorem clock_wedge_orthogonal_side [IsDomain R] (f : Base→+*R) (x : R)
    (h840 : (840:R)≠0) :
    contractCross (sideColumn true x (f baseOpening)) (clockWedgeQ f x)=0 := by
  let p:=sideColumn false (X:R[X]) (C (f baseOpening))
  let q:=sideColumn true (X:R[X]) (C (f baseOpening))
  let fx:=C.comp f
  let Cx:=centerTwoPoly (f baseOpening)
  have wedge (i : Fin 3) : cross p q i=Cx*clockWedgeQ fx (X:R[X]) i := by
    have e := actual_cross_factor fx (X:R[X]) i
    change cross p q i=centerTwoCubic (C (f baseOpening)) (X:R[X])*clockWedgeQ fx X i at e
    rw [←center_two_poly_literal] at e
    exact e
  have z : contractCross q (cross p q)=0 := by
    rw [←det_as_cross]
    unfold Segre.det
    ring
  have sum : Cx*contractCross q (clockWedgeQ fx (X:R[X]))=0 := by
    simp only [contractCross,wedge] at z ⊢
    linear_combination z
  have nc : Cx≠0 := by
    intro dead
    have e:=congrArg Polynomial.leadingCoeff dead
    change (centerTwoPoly (f baseOpening)).leadingCoeff=(0:R[X]).leadingCoeff at e
    rw [centerTwoPoly,leadingCoeff_cubic h840,leadingCoeff_zero] at e
    exact h840 e
  have L : contractCross q (clockWedgeQ fx (X:R[X]))=0 :=
    (mul_eq_zero.mp sum).resolve_left nc
  let h:=evalRingHom x
  have cf : h.comp fx=f := by
    apply RingHom.ext
    intro a
    change (C (f a)).eval x=f a
    exact eval_C
  have qRead : mapColumn h q=sideColumn true x (f baseOpening) := by
    change mapColumn (evalRingHom x) (sideColumn true (X:R[X]) (C (f baseOpening)))=_
    rw [side_column_map]
    simp only [coe_evalRingHom,eval_X,eval_C]
  have values (i : Fin 3) : h (clockWedgeQ fx (X:R[X]) i)=clockWedgeQ f x i := by
    rw [clock_wedge_q_map,cf]
    have hx : h (X:R[X])=x := eval_X
    rw [hx]
  have out:=congrArg h L
  simpa only [contract_cross_map,qRead,values,map_zero] using out

theorem clock_wedge_orthogonal [IsDomain R] (f : Base→+*R) (g : R)
    (h840 : (840:R)≠0) :
    contractCross (normalized g (f baseOpening) (2:R) 3) (clockWedgeQ f g)=0 := by
  rw [normalized_three_scale,contract_scale_left,clock_wedge_orthogonal_side f g h840,mul_zero]

theorem literal_raw_wedge_factor (f : Base→+*R) (g : R) :
    let u:=f baseOpening
    let z:=normalized g u (2:R)
    let r:=archiveRawNormalizedR g u (2:R)
    let t:=centerTwoCubic u g
    let k:=clockWedgeScale g
    let q:=clockWedgeQ f g
    r 0=t*(k*contractCross (z 1) q) ∧ r 1= -(t*(k*contractCross (z 0) q)) := by
  let u:=f baseOpening
  let z:=normalized g u (2:R)
  let r:=archiveRawNormalizedR g u (2:R)
  let t:=centerTwoCubic u g
  let k:=clockWedgeScale g
  let q:=clockWedgeQ f g
  have W (i : Fin 3) : cross (z 2) (z 3) i=t*(k*q i) := literal_normalized_wedge_factor f g i
  constructor
  · change Segre.det (z 1) (z 2) (z 3)=t*(k*contractCross (z 1) q)
    rw [det_as_cross]
    simp only [contractCross,W]
    ring
  · change -Segre.det (z 0) (z 2) (z 3)= -(t*(k*contractCross (z 0) q))
    rw [det_as_cross]
    simp only [contractCross,W]
    ring

/-- Alternating determinant identity in the stock (ab,ac,bc) order.
It is valid before assuming Q is perpendicular to w. -/
theorem contract_cross_det_difference (p q a w : Segre.Col R) (l : Fin 3→R) :
    contractCross q l*Segre.det p a w-contractCross p l*Segre.det q a w=
      Segre.det p q w*contractCross a l-Segre.det p q a*contractCross w l := by
  simp only [contractCross,Segre.det]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
