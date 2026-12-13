module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3RightFrontDotRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightCoreIngress
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftMassLimbOne
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticTimeCarry
import Mathlib.Tactic.Ring

@[expose] public section

/-! First selected right mass carry, at the same width and
quartic fold as left z, but using the actual q1 shift. The
two concrete right dot fits remain explicit. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial
open IntegerPolyRootReplay (ZP eval shift eval_shift)
open IntegerPolyRootReplay.Packing (Expr equalCheck eq_of_packed)
open VerticalHistorical (i38JetMk i38_jet_mk_nil)
open ArchiveQ0.ExteriorPencil.NormalizedColumns (W)

def quadraticW0I3RightMassQ1Tape : QuadraticTimeTapes := quadraticTapePrefix 16 quadraticW0R1SmallTape

def quadraticW0I3RightMassExpr (N Wt : QuadraticTimeTapes) (j : Fin 4) : Expr :=
  .minus
    (quadraticTapeProductExpr quadraticW0I3LeftMassQ0Tape N j)
    (.coeff 13 (quadraticTapeProductExpr quadraticW0I3RightMassQ1Tape Wt j))

def quadraticW0I3RightMassOneCheck (base : ℕ) (N Wt : QuadraticTimeTapes) (rem high : ZP) : Bool :=
  equalCheck base (quadraticW0I3RightMassExpr N Wt 1)
    (.plus (.atom rem) (.times (.atom (shift [1] 16)) (.atom high)))

section Ring
variable {R : Type*} [CommRing R]

theorem quadratic_W0_I3_right_mass_limb_one_read (t : R) (base : ℕ)
    (N Wt : QuadraticTimeTapes) (rem high : ZP) (nil : t^16=0)
    (checked : quadraticW0I3RightMassOneCheck base N Wt rem high=true) :
    IntegerPolyRootReplay.Packing.read t (quadraticW0I3RightMassExpr N Wt 1)=eval rem t := by
  have sh : eval (shift [1] 16) t=t^16 := by
    rw [eval_shift]
    simp [IntegerPolyRootReplay.eval]
  have h : equalCheck base (quadraticW0I3RightMassExpr N Wt 1)
      (.plus (.atom rem) (.times (.atom (shift [1] 16)) (.atom high)))=true := checked
  have e:=eq_of_packed t h
  simpa only [IntegerPolyRootReplay.Packing.read,sh,nil,zero_mul,add_zero] using e

private theorem i3_right_mass_expr_eval (t : R) (N Wt : QuadraticTimeTapes) (j : Fin 4) :
    IntegerPolyRootReplay.Packing.read t (quadraticW0I3RightMassExpr N Wt j)=
      IntegerPolyRootReplay.Packing.read t (quadraticTapeProductExpr quadraticW0I3LeftMassQ0Tape N j)-
      13*IntegerPolyRootReplay.Packing.read t (quadraticTapeProductExpr quadraticW0I3RightMassQ1Tape Wt j) := by
  simp only [quadraticW0I3RightMassExpr,IntegerPolyRootReplay.Packing.read,Int.cast_ofNat]

theorem quadratic_W0_I3_right_mass_expr_radical_read (t z : R) (rel : z^4=10*z^2-1)
    (N Wt : QuadraticTimeTapes) :
    quadraticTapeRead t z
        (fun j=>IntegerPolyRootReplay.Packing.data (quadraticW0I3RightMassExpr N Wt j))=
      quadraticTapeRead t z quadraticW0I3LeftMassQ0Tape*quadraticTapeRead t z N-
        (13*quadraticTapeRead t z quadraticW0I3RightMassQ1Tape)*quadraticTapeRead t z Wt := by
  rw [show (13*quadraticTapeRead t z quadraticW0I3RightMassQ1Tape)*quadraticTapeRead t z Wt=
    13*(quadraticTapeRead t z quadraticW0I3RightMassQ1Tape*quadraticTapeRead t z Wt) by ring]
  rw [reduced_product_read t z rel quadraticW0I3LeftMassQ0Tape N,
    reduced_product_read t z rel quadraticW0I3RightMassQ1Tape Wt]
  simp only [quadraticTapeRead,IntegerPolyRootReplay.Packing.data_eval,i3_right_mass_expr_eval]
  ring

end Ring

variable {K : Type*} [Field K] [CharZero K]

def QuadraticW0I3RightMassDotFit (a b : K) (N Wt : QuadraticTimeTapes) : Prop :=
  let m:=i38JetMk K 15
  let t:=m X
  let z:=m (C (a+b))
  let u:=m (C (1+a))
  let d:=m (C (quadraticW0Den:K))
  let p:=quadraticSharedPairs d (quadraticW0I3LeftMassPower16 a b)
  quadraticTapeRead t z N=
    quadraticI3SixPairSum (quadraticI3FrontMassBank t (quadraticI3RearClockDeflated t (quadraticI3RearPairs u))) p ∧
  quadraticTapeRead t z Wt=quadraticI3SixPairSum (quadraticI3FrontMassBank t (W t u)) p

theorem actual_quadratic_W0_I3_right_mass_expr_of_dots (a b : K) (ha : a^2=2) (hb : b^2=3)
    (N Wt : QuadraticTimeTapes) (fit : QuadraticW0I3RightMassDotFit a b N Wt) :
    let m:=i38JetMk K 15
    let t:=m X
    let z:=m (C (a+b))
    let u:=C (1+a)
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let q:=quadraticW0StrippedPolynomial a b ha hb
    quadraticTapeRead t z (fun j=>IntegerPolyRootReplay.Packing.data (quadraticW0I3RightMassExpr N Wt j))=
      m (C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)*(quadraticI3ShortDeck u v q 4).z) := by
  let m:=i38JetMk K 15
  let t:=m (X:K[X])
  let z:=m (C (a+b))
  let u : K[X]:=C (1+a)
  let v:=quadraticJetCentre b (quadraticLiteralJet a b)
  let q:=quadraticW0StrippedPolynomial a b ha hb
  let S : K[X]:=C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)
  have nil : t^16=0 := i38_jet_mk_nil (K:=K) 15
  have rel : z^4=10*z^2-1 := quadratic_W0_I3_left_mass_jet_quartic a b ha hb
  have h0 : quadraticTapeRead t z quadraticW0I3LeftMassQ0Tape=quadraticTapeRead t z quadraticW0R0SmallTape :=
    quadratic_tape_prefix_read_of_nil t z 16 _ nil
  have h1 : quadraticTapeRead t z quadraticW0I3RightMassQ1Tape=quadraticTapeRead t z quadraticW0R1SmallTape :=
    quadratic_tape_prefix_read_of_nil t z 16 _ nil
  have hn:=fit.1
  have hw:=fit.2
  have e:=quadratic_W0_I3_right_mass_expr_radical_read t z rel N Wt
  rw [h0,h1,hn,hw] at e
  have mass:=(actual_quadratic_W0_I3_right_core_ingress m a b ha hb (quadraticW0I3LeftMassPower16 a b)
    (actual_quadratic_W0_I3_left_mass_power16 a b ha hb)).1
  have z4:=(quadratic_I3_short_right_mass_defect u v q (actual_quadratic_W0_short_input_zeros a b ha hb).1).1
  change (quadraticI3ShortDeck u v q 4).z=quadraticI3LeftMassCore X v u (q 0) (q 1).divX at z4
  change _=m (S*(quadraticI3ShortDeck u v q 4).z)
  rw [z4]
  exact e.trans mass

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
