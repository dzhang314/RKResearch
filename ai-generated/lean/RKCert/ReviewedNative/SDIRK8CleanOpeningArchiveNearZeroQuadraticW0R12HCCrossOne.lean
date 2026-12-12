module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HCrossOne
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HBCrossActual
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C1Support
import Mathlib.Tactic.Ring

@[expose] public section

/-! H.c is U.a R.b - U.b R.a. The first front has width 29,
the second width 28, against the same width-32 rear prefix.
Only radical limb 1 is selected. The physical arm scaling is
proved symbolically, without a computed result for H.c. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP eval)
open Polynomial
open ArchiveQ0.ExteriorPencil.NormalizedColumns (normalized)
open VerticalHistorical (i38JetMk i38_jet_mk_nil)

def quadraticW0R12HCOneExpr : IntegerPolyRootReplay.Packing.Expr :=
  quadraticR0CrossExpr
    quadraticW0C0StrictTape (quadraticTapePrefix 32 quadraticW0C3MassRemainder)
    quadraticW0C0MassTape (quadraticTapePrefix 32 quadraticW0C3StrictRemainder) 1

def quadraticW0R12HCOneLimbCheck (base : ℕ) (rem high : ZP) : Bool :=
  quadraticCrossWidthLimbCheck 32 base
    quadraticW0C0StrictTape (quadraticTapePrefix 32 quadraticW0C3MassRemainder)
    quadraticW0C0MassTape (quadraticTapePrefix 32 quadraticW0C3StrictRemainder) rem high 1

theorem quadratic_w0_r12_h_c_one_syntax_width :
    quadraticC1ExprWidth quadraticW0R12HCOneExpr=60 := rfl

theorem quadratic_w0_r12_h_c_one_data_width :
    (IntegerPolyRootReplay.Packing.data quadraticW0R12HCOneExpr).length≤60 :=
  (quadratic_c1_expr_data_width quadraticW0R12HCOneExpr).trans
    (le_of_eq quadratic_w0_r12_h_c_one_syntax_width)

theorem quadratic_w0_r12_h_c_one_split_widths (p : ZP) (hw : p.length=60) :
    (p.take 32).length=32 ∧ (p.drop 32).length=28 :=
  quadratic_w0_r12_h_b_one_split_widths p hw

theorem quadratic_w0_r12_h_c_one_read {R : Type*} [CommRing R]
    (t : R) (base : ℕ) (rem high : ZP) (nil : t^32=0)
    (checked : quadraticW0R12HCOneLimbCheck base rem high=true) :
    IntegerPolyRootReplay.Packing.read t quadraticW0R12HCOneExpr=eval rem t :=
  quadratic_cross_width_limb_read t 32 base
    quadraticW0C0StrictTape (quadraticTapePrefix 32 quadraticW0C3MassRemainder)
    quadraticW0C0MassTape (quadraticTapePrefix 32 quadraticW0C3StrictRemainder) rem high 1 nil checked

private theorem h_c_arm_scale {R : Type*} [CommRing R] (d ua ub ra rb : R) :
    ((2*d)*ua)*((2*d^6)*rb)-((2*d)*ub)*((2*d^6)*ra)=
      (4*d^7)*(ua*rb-ub*ra) := by
  ring

theorem actual_quadratic_W0_h_c_arms_read_32 {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let m:=i38JetMk K 31
    let t:=m X
    let z:=m (C (a+b))
    let u:=m (C (1+a))
    let v:=m (quadraticJetCentre b (quadraticLiteralJet a b))
    let d:=m (C (quadraticW0Den:K))
    quadraticTapeRead t z quadraticW0C0StrictTape*
      quadraticTapeRead t z (quadraticTapePrefix 32 quadraticW0C3MassRemainder)-
    quadraticTapeRead t z quadraticW0C0MassTape*
      quadraticTapeRead t z (quadraticTapePrefix 32 quadraticW0C3StrictRemainder)=
    (4*d^7)*((normalized t u v 0).a*(normalized t u v 3).b-
             (normalized t u v 0).b*(normalized t u v 3).a) := by
  let m:=i38JetMk K 31
  let t:=m (X:K[X])
  let z:=m (C (a+b))
  let u:=m (C (1+a))
  let v:=m (quadraticJetCentre b (quadraticLiteralJet a b))
  let d:=m (C (quadraticW0Den:K))
  change quadraticTapeRead t z quadraticW0C0StrictTape*
      quadraticTapeRead t z (quadraticTapePrefix 32 quadraticW0C3MassRemainder)-
    quadraticTapeRead t z quadraticW0C0MassTape*
      quadraticTapeRead t z (quadraticTapePrefix 32 quadraticW0C3StrictRemainder)=
    (4*d^7)*((normalized t u v 0).a*(normalized t u v 3).b-
             (normalized t u v 0).b*(normalized t u v 3).a)
  have nil : t^32=0 := i38_jet_mk_nil (K:=K) 31
  have ua : quadraticTapeRead t z quadraticW0C0StrictTape=(2*d)*(normalized t u v 0).a :=
    actual_quadratic_W0_strict_c0_a_checked m a b ha hb
  have ub : quadraticTapeRead t z quadraticW0C0MassTape=(2*d)*(normalized t u v 0).b :=
    actual_quadratic_W0_mass_c0_b_checked m a b ha hb
  have ra : quadraticTapeRead t z quadraticW0C3StrictRemainder=(2*d^6)*(normalized t u v 3).a :=
    actual_quadratic_W0_rear_strict_read_32 a b ha hb
  obtain ⟨rb,_⟩ := actual_quadratic_W0_rear_polar_read_32 a b ha hb
  change quadraticTapeRead t z quadraticW0C3MassRemainder=(2*d^6)*(normalized t u v 3).b at rb
  rw [quadratic_tape_prefix_read_of_nil t z 32 quadraticW0C3MassRemainder nil,
    quadratic_tape_prefix_read_of_nil t z 32 quadraticW0C3StrictRemainder nil,ua,ub,ra,rb]
  exact h_c_arm_scale d (normalized t u v 0).a (normalized t u v 0).b
    (normalized t u v 3).a (normalized t u v 3).b

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
