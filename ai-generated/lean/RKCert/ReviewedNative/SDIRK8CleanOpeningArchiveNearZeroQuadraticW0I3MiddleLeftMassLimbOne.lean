module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftMassDotRead
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticTimeCarry
import Mathlib.Tactic.Ring

@[expose] public section

/-! The z¹ component of the W=0 left z coordinate uses the
unchanged quartic fold and the sixteen-slot cut. Both dot
fixtures and the signed carry remain explicit hypotheses. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial
open IntegerPolyRootReplay (ZP eval shift eval_shift)
open IntegerPolyRootReplay.Packing (Expr equalCheck eq_of_packed)
open VerticalHistorical (i38JetMk)

def quadraticW0I3MiddleLeftMassExpr (N W : QuadraticTimeTapes) (j : Fin 4) : Expr :=
  .minus
    (quadraticTapeProductExpr quadraticW0I3LeftMassQ0Tape N j)
    (.coeff 13 (quadraticTapeProductExpr quadraticW0I3LeftMassQ2Tape W j))

theorem quadratic_W0_I3_left_mass_limb_one_fold (N W : QuadraticTimeTapes) :
    quadraticW0I3MiddleLeftMassExpr N W 1=
      .minus
        (.minus (quadraticRawTapeProduct quadraticW0I3LeftMassQ0Tape N 1)
          (quadraticRawTapeProduct quadraticW0I3LeftMassQ0Tape N 5))
        (.coeff 13 (.minus (quadraticRawTapeProduct quadraticW0I3LeftMassQ2Tape W 1)
          (quadraticRawTapeProduct quadraticW0I3LeftMassQ2Tape W 5))) := rfl

def quadraticW0I3MiddleLeftMassOneCheck (base : ℕ) (N W : QuadraticTimeTapes) (rem high : ZP) : Bool :=
  equalCheck base (quadraticW0I3MiddleLeftMassExpr N W 1)
    (.plus (.atom rem) (.times (.atom (shift [1] 16)) (.atom high)))

section Ring
variable {R : Type*} [CommRing R]

theorem quadratic_W0_I3_left_mass_limb_one_read (t : R) (base : ℕ)
    (N W : QuadraticTimeTapes) (rem high : ZP) (nil : t^16=0)
    (checked : quadraticW0I3MiddleLeftMassOneCheck base N W rem high=true) :
    IntegerPolyRootReplay.Packing.read t (quadraticW0I3MiddleLeftMassExpr N W 1)=eval rem t := by
  have sh : eval (shift [1] 16) t=t^16 := by
    rw [eval_shift]
    simp [IntegerPolyRootReplay.eval]
  have h : equalCheck base (quadraticW0I3MiddleLeftMassExpr N W 1)
      (.plus (.atom rem) (.times (.atom (shift [1] 16)) (.atom high)))=true := checked
  have e:=eq_of_packed t h
  simpa only [IntegerPolyRootReplay.Packing.read,sh,nil,zero_mul,add_zero] using e

private theorem i3_left_mass_expr_eval (t : R) (N W : QuadraticTimeTapes) (j : Fin 4) :
    IntegerPolyRootReplay.Packing.read t (quadraticW0I3MiddleLeftMassExpr N W j)=
      IntegerPolyRootReplay.Packing.read t (quadraticTapeProductExpr quadraticW0I3LeftMassQ0Tape N j)-
      13*IntegerPolyRootReplay.Packing.read t (quadraticTapeProductExpr quadraticW0I3LeftMassQ2Tape W j) := by
  simp only [quadraticW0I3MiddleLeftMassExpr,IntegerPolyRootReplay.Packing.read,Int.cast_ofNat]

theorem quadratic_W0_I3_left_mass_expr_radical_read (t z : R) (rel : z^4=10*z^2-1)
    (N W : QuadraticTimeTapes) :
    quadraticTapeRead t z
        (fun j=>IntegerPolyRootReplay.Packing.data (quadraticW0I3MiddleLeftMassExpr N W j))=
      quadraticTapeRead t z quadraticW0I3LeftMassQ0Tape*quadraticTapeRead t z N-
        (13*quadraticTapeRead t z quadraticW0I3LeftMassQ2Tape)*quadraticTapeRead t z W := by
  rw [show (13*quadraticTapeRead t z quadraticW0I3LeftMassQ2Tape)*quadraticTapeRead t z W=
    13*(quadraticTapeRead t z quadraticW0I3LeftMassQ2Tape*quadraticTapeRead t z W) by ring]
  rw [reduced_product_read t z rel quadraticW0I3LeftMassQ0Tape N,
    reduced_product_read t z rel quadraticW0I3LeftMassQ2Tape W]
  simp only [quadraticTapeRead,IntegerPolyRootReplay.Packing.data_eval,i3_left_mass_expr_eval]
  ring

end Ring

variable {K : Type*} [Field K] [CharZero K]

theorem actual_quadratic_W0_I3_left_mass_expr_of_dot_tapes (a b : K) (ha : a^2=2) (hb : b^2=3)
    (N W : QuadraticTimeTapes) (fit : QuadraticW0I3MiddleLeftMassDotFit a b N W) :
    let m:=i38JetMk K 15
    let t:=m X
    let z:=m (C (a+b))
    let u:=C (1+a)
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let q:=quadraticW0StrippedPolynomial a b ha hb
    quadraticTapeRead t z
        (fun j=>IntegerPolyRootReplay.Packing.data (quadraticW0I3MiddleLeftMassExpr N W j))=
      m (C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)*(quadraticI3ShortDeck u v q 3).z) := by
  let m:=i38JetMk K 15
  let t:=m (X:K[X])
  let z:=m (C (a+b))
  have rel : z^4=10*z^2-1 := quadratic_W0_I3_left_mass_jet_quartic a b ha hb
  have hn:=fit.1
  have hw:=fit.2
  have e:=quadratic_W0_I3_left_mass_expr_radical_read t z rel N W
  rw [hn,hw] at e
  exact e.trans (actual_quadratic_W0_I3_left_z_ingress a b ha hb)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
