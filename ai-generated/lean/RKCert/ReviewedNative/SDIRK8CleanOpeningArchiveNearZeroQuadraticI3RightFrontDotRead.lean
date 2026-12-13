module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3RightFrontPairBank
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftMassDotRead
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3MiddleLeftDotCircuit
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C2StrictCircuit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! Reuse the existing affine-weight expression builder
and its checked prefix reader. Only the positive shared
head-pair code and the right weight fit are new. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP eval)
open IntegerPolyRootReplay.Packing (read)

def quadraticI3RightSharedPairCode : Fin 6→List (ℤ×Fin 7) :=
  ![[(4,6),(-8,5),(4,4)],
    [(-8,6),(28,5),(-28,4),(8,3)],
    [(4,6),(-20,5),(36,4),(-28,3),(8,2)],
    [(16,6),(-80,5),(132,4),(-80,3),(16,2)],
    [(-8,6),(52,5),(-128,4),(148,3),(-80,2),(16,1)],
    [(4,6),(-32,5),(104,4),(-176,3),(164,2),(-80,1),(16,0)]]

variable {R : Type*} [CommRing R]

theorem quadratic_I3_right_shared_pair_code (d : R) (p : Fin 6→R) (i : Fin 6) :
    quadraticSharedPairs d p i=
      quadraticC2Linear (quadraticI3RightSharedPairCode i) (quadraticHomogeneousPowerTerms d p) := by
  fin_cases i <;> simp [quadraticSharedPairs,quadraticI3RightSharedPairCode,quadraticC2Linear] <;> ring

def QuadraticI3RightWeightFit (t z : R) (w : Fin 6→Fin 2→ZP) (bank : Fin 6→R) : Prop :=
  ∀ i : Fin 6,t^(quadraticC2Shift i)*(eval (w i 0) t+(z^3-9*z)*eval (w i 1) t)=bank i

theorem quadratic_I3_right_front_circuit_read (t z : R) (d : ℤ) (p : Fin 6→QuadraticTimeTapes)
    (w : Fin 6→Fin 2→ZP) (bank : Fin 6→R) (hz : z^4=10*z^2-1)
    (weights : QuadraticI3RightWeightFit t z w bank) :
    quadraticC2ZRead z (fun j=>read t (quadraticI3LeftDotExpr quadraticI3RightSharedPairCode d p w j))=
      quadraticI3SixPairSum bank (quadraticSharedPairs (d:R) (fun k=>quadraticTapeRead t z (p k))) := by
  let P:=fun k=>quadraticTapeRead t z (p k)
  let Q:=quadraticSharedPairs (d:R) P
  have each (i : Fin 6) :
      let s:=quadraticC2LinearExpr (quadraticI3RightSharedPairCode i) (quadraticC2TExpr d p)
      t^(quadraticC2Shift i)*(eval (w i 0) t*quadraticC2ZRead z (fun j=>read t (s j))+
        eval (w i 1) t*quadraticC2ZRead z (fun j=>read t (quadraticC2OmegaExpr s j)))=bank i*Q i := by
    dsimp only
    have pcode : quadraticC2ZRead z (fun j=>read t
        (quadraticC2LinearExpr (quadraticI3RightSharedPairCode i) (quadraticC2TExpr d p) j))=Q i :=
      (i3_left_dot_power_code t z (quadraticI3RightSharedPairCode i) d p).trans
        (quadratic_I3_right_shared_pair_code (d:R) P i).symm
    rw [quadratic_c2_omega_z_read t z _ hz,pcode,←weights i]
    ring
  rw [i3_left_dot_omega_sum]
  simpa only [quadraticI3SixPairSum,quadraticC2Sum] using congrArg quadraticC2Sum (funext each)

theorem quadratic_I3_right_front_prefix_read (t z : R) (width : ℕ)
    (d : ℤ) (p : Fin 6→QuadraticTimeTapes) (w : Fin 6→Fin 2→ZP)
    (rem : QuadraticTimeTapes) (bank : Fin 6→R) (nil : t^width=0) (hz : z^4=10*z^2-1)
    (weights : QuadraticI3RightWeightFit t z w bank)
    (fit : ∀ j : Fin 4,quadraticI3LeftDotWindowFit width quadraticI3RightSharedPairCode d p w rem j) :
    quadraticTapeRead t z rem=
      quadraticI3SixPairSum bank (quadraticSharedPairs (d:R) (fun k=>quadraticTapeRead t z (p k))) :=
  (quadratic_I3_left_dot_window_read t z width d p w quadraticI3RightSharedPairCode rem nil fit).trans
    (quadratic_I3_right_front_circuit_read t z d p w bank hz weights)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
