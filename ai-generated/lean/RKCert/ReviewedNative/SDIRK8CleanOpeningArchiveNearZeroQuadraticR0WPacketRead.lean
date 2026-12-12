module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticR0MassPolarBank
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C2StrictCircuit
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C2StrictCircuit
import Mathlib.Tactic.Ring

@[expose] public section

/-! Reuse the paid W-right circuit with a supplied short weight
bank. Its negative sign and the exact 33-slot carry target are
kept. The only new stock-column specialization is c2.b. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP eval shift eval_shift)
open IntegerPolyRootReplay.Packing (Expr equalCheck eq_of_packed)

variable {R : Type*} [CommRing R]

theorem quadratic_r0_w_packet_read (t a z : R) (d : ℤ) (p : Fin 6→QuadraticTimeTapes)
    (w : Fin 6→Fin 2→ZP) (hz : z^4=10*z^2-1) (ha : z^3-9*z=2*a) :
    quadraticC2ZRead z (fun j=>IntegerPolyRootReplay.Packing.read t
      (quadraticC2FullExpr (quadraticC2TExpr d p) w j))=
      -quadraticC2Sum (fun i=>
        (2*(eval (w i 0) t+a*eval (w i 1) t))*
          quadraticScaledW t (quadraticSharedPairs (d:R) (fun k=>quadraticTapeRead t z (p k)))
            (quadraticC2Pair i).1 (quadraticC2Pair i).2) := by
  let T:=quadraticC2TExpr d p
  let S:=quadraticSharedPairs (d:R) (fun k=>quadraticTapeRead t z (p k))
  have same (i : Fin 6) :
      t^(quadraticC2Shift i)*
        ((2*eval (w i 0) t)*quadraticC2ZRead z
          (fun j=>IntegerPolyRootReplay.Packing.read t (quadraticC2WExpr T i j))+
          eval (w i 1) t*quadraticC2ZRead z
            (fun j=>IntegerPolyRootReplay.Packing.read t (quadraticC2OmegaExpr (quadraticC2WExpr T i) j)))=
      (2*(eval (w i 0) t+a*eval (w i 1) t))*
        quadraticScaledW t S (quadraticC2Pair i).1 (quadraticC2Pair i).2 := by
    have hw : quadraticScaledW t S (quadraticC2Pair i).1 (quadraticC2Pair i).2=
        t^(quadraticC2Shift i)*quadraticC2ZRead z
          (fun j=>IntegerPolyRootReplay.Packing.read t (quadraticC2WExpr T i j)) :=
      quadratic_c2_w_actual t z d p i
    rw [quadratic_c2_omega_z_read t z (quadraticC2WExpr T i) hz,ha,hw]
    ring
  rw [quadratic_c2_full_z_read]
  exact congrArg (fun f : Fin 6→R=>-quadraticC2Sum f) (funext same)

/-- Abstract over an expression, its four target tapes and a
radix whose checks are already true. No actual check evaluated. -/
theorem quadratic_r0_packet_carry_read (t z : R) (p : Fin 4→Expr) (r c : QuadraticTimeTapes)
    (base : ℕ) (nil : t^33=0)
    (paid : ∀ j : Fin 4,equalCheck base (p j) (quadraticC2TargetExpr r c j)=true) :
    quadraticC2ZRead z (fun j=>IntegerPolyRootReplay.Packing.read t (p j))=
      quadraticTapeRead t z r := by
  have sh : eval (shift [1] 33) t=t^33 := by
    rw [eval_shift]
    simp [eval]
  have e (j : Fin 4) : IntegerPolyRootReplay.Packing.read t (p j)=eval (r j) t := by
    have h := eq_of_packed t (paid j)
    simpa only [quadraticC2TargetExpr,IntegerPolyRootReplay.Packing.read,sh,nil,zero_mul,add_zero] using h
  simp only [quadraticC2ZRead,quadraticTapeRead,e]

theorem quadratic_w0_c2_mass_circuit_of_weights (t a z : R) (d : ℤ) (p : Fin 6→QuadraticTimeTapes)
    (w : Fin 6→Fin 2→ZP) (hz : z^4=10*z^2-1) (ha : z^3-9*z=2*a)
    (fit : ∀ i : Fin 6,eval (w i 0) t+a*eval (w i 1) t=
      quadraticR0PolarPairWeight quadraticR0MassMatrix (quadraticR0StrictMatrix t)
        (quadraticW0LeftJ t a) (quadraticC2Pair i).1 (quadraticC2Pair i).2) :
    quadraticC2ZRead z (fun j=>IntegerPolyRootReplay.Packing.read t
      (quadraticC2FullExpr (quadraticC2TExpr d p) w j))=
      2*(quadraticScaledColumns t (1+a) (d:R) (quadraticTapeRead t z (p 0))
        (quadraticSharedPairs (d:R) (fun k=>quadraticTapeRead t z (p k))) 2).b := by
  rw [quadratic_r0_w_packet_read t a z d p w hz ha,quadratic_w0_column2_mass_double,
    quadratic_c2_contract_pairs]
  simp only [fit]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
