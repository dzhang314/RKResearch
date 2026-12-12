module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveRawGateTensorPolynomial
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2CubicDivisibility
import Mathlib.Tactic.Ring

@[expose] public section

/-! At V=0, only the outer tensor's constant row can contribute.
The two packed scalar checks below are hypotheses in this module.
They concern the real and sqrt(2) components of this single row. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Model
open RegularClock
open RegularClock.KroneckerSource (tensorValue)
open VerticalCenter2Model (rawGate raw_gate_center_zero_tensor)
open VerticalCenter2Cross (baseOpening mulReal mulImag)
open IntegerPolyRootReplay IntegerPolyRootReplay.QuadraticAffine IntegerPolyRootReplay.Packing

def centerZeroCubic {R : Type*} [CommRing R] (u g : R) : R :=
  (111*u-268)+6*(357-147*u)*g+42*(36*u-96)*g^2+2352*g^3

def centerZeroCubicQ : QL := ([-157,1260,-2520,2352],[111,-882,1512])

/-- A single component of a weighted Horner contraction. This circuit
uses the literal tensor row as its atoms; it does not re-expand them. -/
def q0Component (projection : Base→ℤ) (w : Base) : List ZP→Expr
  | []=>.atom []
  | p::ps=>.plus (.coeff (projection w) (.atom p))
      (q0Component projection (w*baseOpening) ps)

section Transfer
variable {R : Type*} [CommRing R]

private theorem zero_outer_tensor (g u : R) (p : List ZP) (ps : List (List ZP)) :
    tensorValue g u (0:R) (p::ps)=KroneckerSource.horner u (p.map fun t=>eval t g) := by
  simp only [tensorValue,List.map_cons,KroneckerSource.horner,zero_mul,add_zero]

theorem center_zero_tensor_q0 (g u : R) :
    tensorValue g u 0 SymmetricSource.coefficients=
      KroneckerSource.horner u (SymmetricSource.q0.map fun p=>eval p g) :=
  zero_outer_tensor g u SymmetricSource.q0 _

private theorem component_scalar_read (f : Base→+*R) (g : R) (w : Base) (p : List ZP) :
    Packing.read g (q0Component Zsqrtd.re w p)+
      f (Zsqrtd.sqrtd:Base)*Packing.read g (q0Component Zsqrtd.im w p)=
        f w*KroneckerSource.horner (f baseOpening) (p.map fun a=>eval a g) := by
  induction p generalizing w with
  | nil=>simp only [q0Component,Packing.read,eval,List.map_nil,
      KroneckerSource.horner,mul_zero,add_zero]
  | cons a p ih=>
    have wRead : (w.re:R)+f (Zsqrtd.sqrtd:Base)*(w.im:R)=f w := by
      simpa only [semRead,qconst,eval,mul_zero,add_zero] using read_const f g w
    calc
      _=((w.re:R)+f (Zsqrtd.sqrtd:Base)*(w.im:R))*eval a g+
          (Packing.read g (q0Component Zsqrtd.re (w*baseOpening) p)+
            f (Zsqrtd.sqrtd:Base)*Packing.read g (q0Component Zsqrtd.im (w*baseOpening) p)) := by
        simp only [q0Component,Packing.read]
        ring
      _=_ := by
        rw [wRead,ih (w*baseOpening),map_mul]
        simp only [List.map_cons,KroneckerSource.horner]
        ring

private theorem read_product (f : Base→+*R) (g : R) (p q : QL) :
    Packing.read g (mulReal p q)+f (Zsqrtd.sqrtd:Base)*Packing.read g (mulImag p q)=
      semRead f g p*semRead f g q := by
  have t : f (Zsqrtd.sqrtd:Base)*f (Zsqrtd.sqrtd:Base)=(2:R) := by
    simpa only [map_mul,map_ofNat] using congrArg f
      (show (Zsqrtd.sqrtd:Base)*Zsqrtd.sqrtd=2 by decide)
  simp only [mulReal,mulImag,Packing.read,semRead,Int.cast_ofNat]
  rw [←t]
  ring

theorem center_zero_cubic_q_read (f : Base→+*R) (g : R) :
    semRead f g centerZeroCubicQ=centerZeroCubic (f baseOpening) g := by
  simp [semRead,centerZeroCubicQ,eval,centerZeroCubic,baseOpening]
  ring

theorem center_zero_tensor_factor_of_checks (f : Base→+*R) (g : R) (h : QL)
    {B : ℕ}
    (hr : equalCheck B (q0Component Zsqrtd.re 7 SymmetricSource.q0)
      (mulReal centerZeroCubicQ h)=true)
    (hi : equalCheck B (q0Component Zsqrtd.im 7 SymmetricSource.q0)
      (mulImag centerZeroCubicQ h)=true) :
    (7:R)*tensorValue g (f baseOpening) 0 SymmetricSource.coefficients=
      centerZeroCubic (f baseOpening) g*semRead f g h := by
  have data:=component_scalar_read f g (7:Base) SymmetricSource.q0
  have product:=read_product f g centerZeroCubicQ h
  rw [eq_of_packed g hr,eq_of_packed g hi] at data
  rw [center_zero_cubic_q_read] at product
  simpa only [center_zero_tensor_q0,map_ofNat] using data.symm.trans product

/-- The factor 7 for the zero slice is absorbed in the positive
global 7⁴ coefficient, not divided out in the target ring. -/
theorem raw_gate_center_zero_factor_of_checks (f : Base→+*R) (g : R) (h : QL)
    {B : ℕ}
    (hr : equalCheck B (q0Component Zsqrtd.re 7 SymmetricSource.q0)
      (mulReal centerZeroCubicQ h)=true)
    (hi : equalCheck B (q0Component Zsqrtd.im 7 SymmetricSource.q0)
      (mulImag centerZeroCubicQ h)=true) :
    rawGate g (f baseOpening) 0=(2:R)^46*7^3*g^6*
      (centerZeroCubic (f baseOpening) g*semRead f g h) := by
  rw [raw_gate_center_zero_tensor]
  calc
    _=(2:R)^46*7^3*g^6*((7:R)*tensorValue g (f baseOpening) 0 SymmetricSource.coefficients) := by ring
    _=_ := by rw [center_zero_tensor_factor_of_checks f g h hr hi]

end Transfer
end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Model
