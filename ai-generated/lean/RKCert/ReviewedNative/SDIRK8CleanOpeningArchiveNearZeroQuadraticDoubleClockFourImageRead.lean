module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockTapeStep
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockLiteralInputs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

@[expose] public section

/-! Four algebraic images of an arbitrary paid time tape.
This uses no characteristic-zero field on the reading side.
Their sum is four times the constant radical rail; no unit
cancellation or clock calculation is done here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial
open IntegerPolyRootReplay (ZP)
open VerticalHistorical (i38JetLift i38_jet_lift_read i38_jet_lift_const i38_jet_lift_gen i38JetPoly)

variable {R : Type*} [CommRing R]

noncomputable def quadraticDoubleImageBase (a : R) (ha : a^2=2) : QuadraticDoubleSqrtTwo→+*R :=
  MonicCoefficientModel.lift (Int.castRingHom R) a
    (double_pair_root (Int.castRingHom R) a (2:ℤ) (by simpa only [map_ofNat] using ha))

noncomputable def quadraticDoubleImageRadical (a b : R) (ha : a^2=2) (hb : b^2=3) :
    QuadraticDoubleRadical→+*R :=
  MonicCoefficientModel.lift (quadraticDoubleImageBase a ha) b
    (double_pair_root (quadraticDoubleImageBase a ha) b (3:QuadraticDoubleSqrtTwo)
      (by simpa only [map_ofNat] using hb))

theorem quadratic_double_image_radical_pack (a b : R) (ha : a^2=2) (hb : b^2=3) (q : QuadraticDoubleZ4) :
    quadraticDoubleImageRadical a b ha hb (quadraticDoubleModelPack q)=q.read a b := by
  have e (r s : ℤ) : quadraticDoubleImageBase a ha (quadraticDoublePair 2 r s)=(r:R)+a*(s:R) := by
    unfold quadraticDoubleImageBase
    simpa only [Int.coe_castRingHom] using double_pair_lift (Int.castRingHom R) a 2 _ r s
  have f (r s : QuadraticDoubleSqrtTwo) :
      quadraticDoubleImageRadical a b ha hb (quadraticDoublePair 3 r s)=
        quadraticDoubleImageBase a ha r+b*quadraticDoubleImageBase a ha s := by
    unfold quadraticDoubleImageRadical
    exact double_pair_lift (quadraticDoubleImageBase a ha) b 3 _ r s
  simp only [quadraticDoubleModelPack,e,f,QuadraticDoubleZ4.read]

noncomputable def quadraticDoubleImageHom (a b g : R) (ha : a^2=2) (hb : b^2=3) (nil : g^6=0) :
    QuadraticDoubleTimeModel→+*R :=
  i38JetLift (n:=5) (quadraticDoubleImageRadical a b ha hb) g nil

theorem quadratic_double_image_time (a b g : R) (ha : a^2=2) (hb : b^2=3) (nil : g^6=0) :
    quadraticDoubleImageHom a b g ha hb nil quadraticDoubleLiteralTime=g :=
  i38_jet_lift_gen _ _ _

theorem quadratic_double_image_const (a b g : R) (ha : a^2=2) (hb : b^2=3) (nil : g^6=0)
    (q : QuadraticDoubleZ4) :
    quadraticDoubleImageHom a b g ha hb nil (quadraticDoubleLiteralConst q)=q.read a b := by
  rw [quadraticDoubleImageHom,quadraticDoubleLiteralConst,i38_jet_lift_const,quadratic_double_image_radical_pack]

theorem quadratic_double_image_tape (a b g : R) (ha : a^2=2) (hb : b^2=3) (nil : g^6=0)
    (p : QuadraticDoubleTimeTape) :
    quadraticDoubleImageHom a b g ha hb nil (quadraticDoubleTapeModel p)=
      ∑ j : Fin 6,(p j).read a b*g^j.val := by
  rw [quadraticDoubleImageHom,i38_jet_lift_read]
  simp only [i38JetPoly,MonicCoefficientModel.coefficientPoly,Polynomial.map_sum,Polynomial.map_mul,
    Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,
    quadraticDoubleTapeModel,MonicCoefficientModel.coeff_ofCoeffs,quadratic_double_image_radical_pack]

def quadraticDoubleImageRealRail (p : QuadraticDoubleTimeTape) : ZP :=
  List.ofFn (fun j : Fin 6 => (p j).r)

private theorem double_image_eval_ofFn (g : R) (n : ℕ) (p : Fin n→ℤ) :
    IntegerPolyRootReplay.eval (List.ofFn p) g=∑ i : Fin n,(p i:R)*g^i.val := by
  induction n with
  | zero => simp [List.ofFn_zero,IntegerPolyRootReplay.eval]
  | succ n ih =>
    rw [List.ofFn_succ,IntegerPolyRootReplay.eval,ih,Fin.sum_univ_succ,Finset.mul_sum]
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

private theorem double_image_trace_coord (p : QuadraticDoubleZ4) (a b : R) :
    p.read a b+p.read a (-b)+p.read (-a) b+p.read (-a) (-b)=4*(p.r:R) := by
  simp only [QuadraticDoubleZ4.read]
  ring

/-- Both negative square roots are supplied by the same two
relations via neg_sq; no physical sign-change premise enters. -/
theorem quadratic_double_four_image_trace (a b g : R) (ha : a^2=2) (hb : b^2=3) (nil : g^6=0)
    (p : QuadraticDoubleTimeTape) :
    quadraticDoubleImageHom a b g ha hb nil (quadraticDoubleTapeModel p)+
    quadraticDoubleImageHom a (-b) g ha (by simpa only [neg_sq] using hb) nil (quadraticDoubleTapeModel p)+
    quadraticDoubleImageHom (-a) b g (by simpa only [neg_sq] using ha) hb nil (quadraticDoubleTapeModel p)+
    quadraticDoubleImageHom (-a) (-b) g (by simpa only [neg_sq] using ha) (by simpa only [neg_sq] using hb)
      nil (quadraticDoubleTapeModel p)=4*IntegerPolyRootReplay.eval (quadraticDoubleImageRealRail p) g := by
  simp only [quadratic_double_image_tape,quadraticDoubleImageRealRail,double_image_eval_ofFn,
    Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [←add_mul,double_image_trace_coord,mul_assoc]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
