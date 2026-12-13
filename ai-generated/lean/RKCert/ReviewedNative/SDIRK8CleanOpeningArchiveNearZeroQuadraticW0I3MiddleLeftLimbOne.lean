module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftIngress
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticTimeCarry
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! One fixed radical limb of the stripped W=0 middle x coordinate.
The two short dot tapes remain hypotheses. No concrete carry is asserted. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial
open IntegerPolyRootReplay (ZP eval shift eval_shift)
open IntegerPolyRootReplay.Packing (Expr equalCheck eq_of_packed)
open VerticalHistorical (I38JetQuotient i38JetMk)

def quadraticW0I3MiddleLeftExpr (N W : QuadraticTimeTapes) (j : Fin 4) : Expr :=
  .minus
    (quadraticTapeProductExpr quadraticW0I3LeftQ0Tape N j)
    (.coeff 13 (quadraticTapeProductExpr quadraticW0I3LeftQ2Tape W j))

theorem quadratic_W0_I3_left_limb_one_fold (N W : QuadraticTimeTapes) :
    quadraticW0I3MiddleLeftExpr N W 1=
      .minus
        (.minus (quadraticRawTapeProduct quadraticW0I3LeftQ0Tape N 1)
          (quadraticRawTapeProduct quadraticW0I3LeftQ0Tape N 5))
        (.coeff 13 (.minus (quadraticRawTapeProduct quadraticW0I3LeftQ2Tape W 1)
          (quadraticRawTapeProduct quadraticW0I3LeftQ2Tape W 5))) := rfl

def quadraticW0I3MiddleLeftOneCheck (base : ℕ) (N W : QuadraticTimeTapes) (rem high : ZP) : Bool :=
  equalCheck base (quadraticW0I3MiddleLeftExpr N W 1)
    (.plus (.atom rem) (.times (.atom (shift [1] 15)) (.atom high)))

section Ring
variable {R : Type*} [CommRing R]

theorem quadratic_W0_I3_left_limb_one_read (t : R) (base : ℕ)
    (N W : QuadraticTimeTapes) (rem high : ZP) (nil : t^15=0)
    (checked : quadraticW0I3MiddleLeftOneCheck base N W rem high=true) :
    IntegerPolyRootReplay.Packing.read t (quadraticW0I3MiddleLeftExpr N W 1)=eval rem t := by
  have sh : eval (shift [1] 15) t=t^15 := by
    rw [eval_shift]
    simp [IntegerPolyRootReplay.eval]
  have h : equalCheck base (quadraticW0I3MiddleLeftExpr N W 1)
      (.plus (.atom rem) (.times (.atom (shift [1] 15)) (.atom high)))=true := checked
  have e:=eq_of_packed t h
  simpa only [IntegerPolyRootReplay.Packing.read,sh,nil,zero_mul,add_zero] using e

private theorem i3_left_expr_eval (t : R) (N W : QuadraticTimeTapes) (j : Fin 4) :
    IntegerPolyRootReplay.Packing.read t (quadraticW0I3MiddleLeftExpr N W j)=
      IntegerPolyRootReplay.Packing.read t (quadraticTapeProductExpr quadraticW0I3LeftQ0Tape N j)-
      13*IntegerPolyRootReplay.Packing.read t (quadraticTapeProductExpr quadraticW0I3LeftQ2Tape W j) := by
  simp only [quadraticW0I3MiddleLeftExpr,IntegerPolyRootReplay.Packing.read,Int.cast_ofNat]

theorem quadratic_W0_I3_left_expr_radical_read (t z : R) (rel : z^4=10*z^2-1)
    (N W : QuadraticTimeTapes) :
    quadraticTapeRead t z
        (fun j=>IntegerPolyRootReplay.Packing.data (quadraticW0I3MiddleLeftExpr N W j))=
      quadraticTapeRead t z quadraticW0I3LeftQ0Tape*quadraticTapeRead t z N-
        (13*quadraticTapeRead t z quadraticW0I3LeftQ2Tape)*quadraticTapeRead t z W := by
  rw [show (13*quadraticTapeRead t z quadraticW0I3LeftQ2Tape)*quadraticTapeRead t z W=
    13*(quadraticTapeRead t z quadraticW0I3LeftQ2Tape*quadraticTapeRead t z W) by ring]
  rw [reduced_product_read t z rel quadraticW0I3LeftQ0Tape N,
    reduced_product_read t z rel quadraticW0I3LeftQ2Tape W]
  simp only [quadraticTapeRead,IntegerPolyRootReplay.Packing.data_eval,i3_left_expr_eval]
  ring

end Ring

variable {K : Type*} [Field K] [CharZero K]

def QuadraticW0I3MiddleLeftDotFit (a b : K) (N W : QuadraticTimeTapes) : Prop :=
  let m:=i38JetMk K 14
  let t:=m X
  let z:=m (C (a+b))
  let u:=m (C (1+a))
  let d:=m (C (quadraticW0Den:K))
  let P:=quadraticW0I3LeftPower15 a b
  quadraticTapeRead t z N=quadraticI3ScaledLeftClock t u d P ∧
    quadraticTapeRead t z W=quadraticI3ScaledLeftWedge t u d P

theorem actual_quadratic_W0_I3_left_expr_of_dot_tapes (a b : K) (ha : a^2=2) (hb : b^2=3)
    (N W : QuadraticTimeTapes) (fit : QuadraticW0I3MiddleLeftDotFit a b N W) :
    let m:=i38JetMk K 14
    let t:=m X
    let z:=m (C (a+b))
    let u:=C (1+a)
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let q:=quadraticW0StrippedPolynomial a b ha hb
    quadraticTapeRead t z
        (fun j=>IntegerPolyRootReplay.Packing.data (quadraticW0I3MiddleLeftExpr N W j))=
      m (C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)*
        quadraticI3LeftCore X u v (q 0) (q 2).divX) := by
  let m:=i38JetMk K 14
  let t:=m (X:K[X])
  let z:=m (C (a+b))
  let f:=m.comp (C:K→+*K[X])
  have h:=biquad_modulus_vanishes a b ha hb
  have hz : (a+b)^4=10*(a+b)^2-1 := by
    simp only [biquadraticModulus,eval₂_add,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_X,eval₂_ofNat,
      eval₂_one,map_ofNat] at h
    linear_combination h
  have rel : z^4=10*z^2-1 := by
    have e:=congrArg f hz
    simpa only [map_pow,map_mul,map_sub,map_one,map_ofNat,f,RingHom.comp_apply,z] using e
  have hn:=fit.1
  have hw:=fit.2
  have e:=quadratic_W0_I3_left_expr_radical_read t z rel N W
  rw [hn,hw] at e
  exact e.trans (actual_quadratic_W0_I3_left_core_ingress a b ha hb)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
