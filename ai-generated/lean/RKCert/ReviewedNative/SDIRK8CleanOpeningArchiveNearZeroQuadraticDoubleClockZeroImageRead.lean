module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockFourImageRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockTerminalRail
import Mathlib.Tactic.Ring

@[expose] public section

/-! The actual sample-zero tape can be read by scalar Horner
in any ring with the two named square roots and a sixth-power
nilpotent. The deck and its countdown are the original ones.
Nothing here evaluates a residue. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open RegularClock
open IntegerPolyRootReplay (ZP)

variable {R S : Type*} [CommRing R] [CommRing S]

def quadraticDoubleZeroImageX (a b g : R) : R :=
  5+2*a+b+g*(27+15*b)

def quadraticDoubleZeroImageY (a b g : R) : R :=
  (1+a)*(3+b+g*(27+15*b))

def quadraticDoubleZeroImageTail (a b g : R) : R :=
  quadraticDoubleScaledTensor g (quadraticDoubleZeroImageX a b g) (quadraticDoubleZeroImageY a b g)
    2 [SymmetricSource.q16,SymmetricSource.q17,SymmetricSource.q18]

def quadraticDoubleZeroImageValue (a b g : R) : R :=
  quadraticDoubleScaledContinue g (quadraticDoubleZeroImageX a b g) (quadraticDoubleZeroImageY a b g)
    18 (SymmetricSource.coefficients.take 16) (quadraticDoubleZeroImageTail a b g)

def quadraticDoubleZeroImageSum (a b g : R) : R :=
  quadraticDoubleZeroImageValue a b g+quadraticDoubleZeroImageValue a (-b) g+
    quadraticDoubleZeroImageValue (-a) b g+quadraticDoubleZeroImageValue (-a) (-b) g

private theorem double_image_arg (a b g : R) (ha : a^2=2) (hb : b^2=3) (nil : g^6=0)
    (p q r : QuadraticDoubleZ4) :
    quadraticDoubleImageHom a b g ha hb nil (quadraticDoubleLiteralArg p q r)=
      p.read a b+g*(q.read a b+g*r.read a b) := by
  simp only [quadraticDoubleLiteralArg,map_add,map_mul,quadratic_double_image_time,
    quadratic_double_image_const]

private theorem double_zero_image_x (a b g : R) (ha : a^2=2) (hb : b^2=3) (nil : g^6=0) :
    quadraticDoubleImageHom a b g ha hb nil (quadraticDoubleLiteralX 0)=
      quadraticDoubleZeroImageX a b g := by
  rw [quadraticDoubleLiteralX,double_image_arg]
  simp only [QuadraticDoubleZ4.read,quadraticDoubleZeroImageX,mul_zero,add_zero,
    Int.cast_ofNat,Int.cast_zero,Int.cast_one,mul_one] <;> ring

private theorem double_zero_image_y (a b g : R) (ha : a^2=2) (hb : b^2=3) (nil : g^6=0) :
    quadraticDoubleImageHom a b g ha hb nil (quadraticDoubleLiteralY 0)=
      quadraticDoubleZeroImageY a b g := by
  rw [quadraticDoubleLiteralY,double_image_arg]
  simp only [QuadraticDoubleZ4.read,quadraticDoubleZeroImageY,mul_zero,add_zero,
    Int.cast_ofNat,Int.cast_zero,Int.cast_one,mul_one] <;> ring

private theorem double_image_tensor_split (f : R→+*S) (g x y : R) (n : ℕ)
    (p q : List (List ZP)) :
    f (quadraticDoubleScaledTensor g x y n (p++q))=
      quadraticDoubleScaledContinue (f g) (f x) (f y) n p
        (quadraticDoubleScaledTensor (f g) (f x) (f y) (n-p.length) q) := by
  rw [quadratic_double_scaled_tensor_map,quadratic_double_scaled_tensor_continue]

private theorem double_zero_image_tensor (a b g : R) (ha : a^2=2) (hb : b^2=3) (nil : g^6=0) :
    quadraticDoubleImageHom a b g ha hb nil (quadraticDoubleLiteralTensor 0)=
      quadraticDoubleZeroImageValue a b g := by
  let f := quadraticDoubleImageHom a b g ha hb nil
  let t := quadraticDoubleLiteralTime
  let x := quadraticDoubleLiteralX 0
  let y := quadraticDoubleLiteralY 0
  let p := SymmetricSource.coefficients.take 16
  let q := SymmetricSource.coefficients.drop 16
  have e : SymmetricSource.coefficients=p++q := (List.take_append_drop 16 _).symm
  have h : f (quadraticDoubleScaledTensor t x y 18 (p++q))=
      quadraticDoubleScaledContinue (f t) (f x) (f y) 18 p
        (quadraticDoubleScaledTensor (f t) (f x) (f y) (18-p.length) q) :=
    double_image_tensor_split f t x y 18 p q
  have ht : f t=g := quadratic_double_image_time a b g ha hb nil
  have hx : f x=quadraticDoubleZeroImageX a b g := double_zero_image_x a b g ha hb nil
  have hy : f y=quadraticDoubleZeroImageY a b g := double_zero_image_y a b g ha hb nil
  have hn : (18:ℕ)-p.length=2 := rfl
  have hq : q=[SymmetricSource.q16,SymmetricSource.q17,SymmetricSource.q18] := rfl
  change f (quadraticDoubleScaledTensor t x y 18 SymmetricSource.coefficients)=_
  calc
    _=f (quadraticDoubleScaledTensor t x y 18 (p++q)) :=
      congrArg (fun rows => f (quadraticDoubleScaledTensor t x y 18 rows)) e
    _=_ := h
    _=_ := by
      unfold quadraticDoubleZeroImageValue quadraticDoubleZeroImageTail
      rw [ht,hx,hy,hn,hq]

theorem quadratic_double_zero_image_actual (a b g : R) (ha : a^2=2) (hb : b^2=3) (nil : g^6=0) :
    quadraticDoubleZeroImageValue a b g=
      quadraticDoubleImageHom a b g ha hb nil (quadraticDoubleTapeModel (quadraticDoubleLiteralTerminalTape 0)) := by
  have h : quadraticDoubleLiteralTensor 0=quadraticDoubleTapeModel (quadraticDoubleLiteralTerminalTape 0) :=
    quadratic_double_tape_fit_replace (quadratic_double_literal_terminal_tape_fit 0)
  exact (double_zero_image_tensor a b g ha hb nil).symm.trans
    (congrArg (quadraticDoubleImageHom a b g ha hb nil) h)

theorem quadratic_double_zero_image_trace (a b g : R) (ha : a^2=2) (hb : b^2=3) (nil : g^6=0) :
    quadraticDoubleZeroImageSum a b g=4*IntegerPolyRootReplay.eval quadraticDoubleTerminalZeroR g := by
  have na : (-a)^2=2 := by simpa only [neg_sq] using ha
  have nb : (-b)^2=3 := by simpa only [neg_sq] using hb
  let p := quadraticDoubleLiteralTerminalTape 0
  have e₀ := quadratic_double_zero_image_actual a b g ha hb nil
  have e₁ := quadratic_double_zero_image_actual a (-b) g ha nb nil
  have e₂ := quadratic_double_zero_image_actual (-a) b g na hb nil
  have e₃ := quadratic_double_zero_image_actual (-a) (-b) g na nb nil
  unfold quadraticDoubleZeroImageSum
  rw [e₀,e₁,e₂,e₃]
  exact quadratic_double_four_image_trace a b g ha hb nil p

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
