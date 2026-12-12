module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveRawGateTensorPolynomial
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2CubicDivisibility
import Mathlib.Tactic.Ring

@[expose] public section

/-! The two projected integer expression trees read the literal
symmetric tensor at V=1, in its original row order. The transfer
uses exact signed integer equalities, not congruences. The checks
are hypotheses here; no complement, minor or lifted root is certified. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
open RegularClock
open RegularClock.KroneckerSource (tensorValue)
open VerticalCenter2Model (rawGate raw_gate_center_one_tensor)
open VerticalCenter2Cross (baseOpening mulReal mulImag cleanBase clean_base_opening)
open IntegerPolyRootReplay IntegerPolyRootReplay.QuadraticAffine IntegerPolyRootReplay.Packing

def centerOneCubic {R : Type*} [CommRing R] (u g : R) : R :=
  (111*u-268)+5*(357-147*u)*g+30*(36*u-96)*g^2+1470*g^3

def centerOneCubicQ : QL := ([-157,1050,-1800,1470],[111,-735,1080])

def rowComponent (projection : Base→ℤ) (a w : Base) : List ZP→Expr
  | []=>.atom []
  | p::ps=>.plus (.coeff (projection w) (.atom p))
      (rowComponent projection a (w*a) ps)

def tensorComponent (projection : Base→ℤ) (a b w : Base) : List (List ZP)→Expr
  | []=>.atom []
  | p::ps=>.plus (rowComponent projection a w p)
      (tensorComponent projection a b (w*b) ps)

/-- The outer multiplier is 7. The inner and outer Horner variables
are respectively U+1 and U, with no coefficient array copied. -/
def centerOneTensorPart (projection : Base→ℤ) : Expr :=
  tensorComponent projection (baseOpening+1) baseOpening 7 SymmetricSource.coefficients

section Transfer
variable {R : Type*} [CommRing R]

private theorem row_scalar_read (f : Base→+*R) (g : R) (a w : Base) (p : List ZP) :
    Packing.read g (rowComponent Zsqrtd.re a w p)+
      f (Zsqrtd.sqrtd:Base)*Packing.read g (rowComponent Zsqrtd.im a w p)=
        f w*KroneckerSource.horner (f a) (p.map fun t=>eval t g) := by
  induction p generalizing w with
  | nil=>simp only [rowComponent,Packing.read,eval,List.map_nil,
      KroneckerSource.horner,mul_zero,add_zero]
  | cons t p ih=>
    have wRead : (w.re:R)+f (Zsqrtd.sqrtd:Base)*(w.im:R)=f w := by
      simpa only [semRead,qconst,eval,mul_zero,add_zero] using read_const f g w
    calc
      _=((w.re:R)+f (Zsqrtd.sqrtd:Base)*(w.im:R))*eval t g+
          (Packing.read g (rowComponent Zsqrtd.re a (w*a) p)+
            f (Zsqrtd.sqrtd:Base)*Packing.read g (rowComponent Zsqrtd.im a (w*a) p)) := by
        simp only [rowComponent,Packing.read]
        ring
      _=_ := by
        rw [wRead,ih (w*a),map_mul]
        simp only [List.map_cons,KroneckerSource.horner]
        ring

/-- Exact scalar interpretation of the two projected tensor expressions. -/
theorem tensor_component_read (f : Base→+*R) (g : R) (a b w : Base)
    (p : List (List ZP)) :
    Packing.read g (tensorComponent Zsqrtd.re a b w p)+
      f (Zsqrtd.sqrtd:Base)*Packing.read g (tensorComponent Zsqrtd.im a b w p)=
        f w*tensorValue g (f a) (f b) p := by
  induction p generalizing w with
  | nil=>simp only [tensorComponent,Packing.read,eval,tensorValue,List.map_nil,
      KroneckerSource.horner,mul_zero,add_zero]
  | cons t p ih=>
    have rd:=row_scalar_read f g a w t
    calc
      _=(Packing.read g (rowComponent Zsqrtd.re a w t)+
          f (Zsqrtd.sqrtd:Base)*Packing.read g (rowComponent Zsqrtd.im a w t))+
          (Packing.read g (tensorComponent Zsqrtd.re a b (w*b) p)+
            f (Zsqrtd.sqrtd:Base)*Packing.read g (tensorComponent Zsqrtd.im a b (w*b) p)) := by
        simp only [tensorComponent,Packing.read]
        ring
      _=_ := by
        rw [rd,ih (w*b),map_mul]
        simp only [tensorValue,List.map_cons,KroneckerSource.horner]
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

theorem center_one_cubic_q_read (f : Base→+*R) (g : R) :
    semRead f g centerOneCubicQ=centerOneCubic (f baseOpening) g := by
  simp [semRead,centerOneCubicQ,eval,centerOneCubic,baseOpening]
  ring

theorem center_one_tensor_factor_of_checks (f : Base→+*R) (g : R) (h : QL)
    {Br Bi : ℕ}
    (hr : equalCheck Br (centerOneTensorPart Zsqrtd.re) (mulReal centerOneCubicQ h)=true)
    (hi : equalCheck Bi (centerOneTensorPart Zsqrtd.im) (mulImag centerOneCubicQ h)=true) :
    (7:R)*tensorValue g (f baseOpening+1) (f baseOpening) SymmetricSource.coefficients=
      centerOneCubic (f baseOpening) g*semRead f g h := by
  have data :
      Packing.read g (centerOneTensorPart Zsqrtd.re)+
        f (Zsqrtd.sqrtd:Base)*Packing.read g (centerOneTensorPart Zsqrtd.im)=
        f (7:Base)*tensorValue g (f (baseOpening+1)) (f baseOpening)
          SymmetricSource.coefficients :=
    tensor_component_read f g (baseOpening+1) baseOpening 7 SymmetricSource.coefficients
  have product:=read_product f g centerOneCubicQ h
  rw [eq_of_packed g hr,eq_of_packed g hi] at data
  rw [center_one_cubic_q_read] at product
  simpa only [map_add,map_one,map_ofNat] using data.symm.trans product

/-- Signed actual raw-gate factor: the positive 7 is absorbed in
the original 7⁴ scalar, not cancelled in the recipient ring. -/
theorem raw_gate_center_one_factor_of_checks (f : Base→+*R) (g : R) (h : QL)
    {Br Bi : ℕ}
    (hr : equalCheck Br (centerOneTensorPart Zsqrtd.re) (mulReal centerOneCubicQ h)=true)
    (hi : equalCheck Bi (centerOneTensorPart Zsqrtd.im) (mulImag centerOneCubicQ h)=true) :
    rawGate g (f baseOpening) (1:R)=(2:R)^46*7^3*g^6*
      (centerOneCubic (f baseOpening) g*semRead f g h) := by
  rw [raw_gate_center_one_tensor]
  calc
    _=(2:R)^46*7^3*g^6*((7:R)*tensorValue g (f baseOpening+1) (f baseOpening)
        SymmetricSource.coefficients) := by ring
    _=_ := by rw [center_one_tensor_factor_of_checks f g h hr hi]

end Transfer
end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
