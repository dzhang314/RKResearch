module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CrossAPilot
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0TapeAssembly

@[expose] public section

/-! The remaining cyclic cross components of the first two
signed tape columns. They reuse exactly the A carry interface
and quartic radical read; no actual coefficient is evaluated. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (eval)

def quadraticW0R0CrossBLimbCheck (j : Fin 4) (base : ℕ) (rem high : IntegerPolyRootReplay.ZP) : Bool :=
  quadraticR0CrossLimbCheck base
    quadraticW0C1ClockTape quadraticW0C2StrictRemainder
    quadraticW0C1StrictTape quadraticW0C2ClockRemainder rem high j

def quadraticW0R0CrossCLimbCheck (j : Fin 4) (base : ℕ) (rem high : IntegerPolyRootReplay.ZP) : Bool :=
  quadraticR0CrossLimbCheck base
    quadraticW0C1StrictTape quadraticW0C2MassRemainder
    quadraticW0C1MassTape quadraticW0C2StrictRemainder rem high j

variable {R : Type*} [CommRing R]

theorem quadratic_r0_cross_read_of_limb_checks (t z : R)
    (hz : z^4=10*z^2-1) (nil : t^33=0)
    (p q r s : QuadraticTimeTapes) (base : Fin 4→ℕ) (rem high : QuadraticTimeTapes)
    (checked : ∀ j : Fin 4,quadraticR0CrossLimbCheck (base j) p q r s (rem j) (high j) j=true) :
    quadraticTapeRead t z rem=
      quadraticTapeRead t z p*quadraticTapeRead t z q-quadraticTapeRead t z r*quadraticTapeRead t z s := by
  have h (j : Fin 4) :
      IntegerPolyRootReplay.Packing.read t (quadraticR0CrossExpr p q r s j)=eval (rem j) t :=
    quadratic_r0_cross_limb_read t (base j) p q r s (rem j) (high j) j nil (checked j)
  simpa only [quadraticTapeRead,IntegerPolyRootReplay.Packing.data_eval,h] using
    quadratic_r0_cross_radical_read t z hz p q r s

theorem quadratic_w0_r0_cross_b_read_of_checks (t z : R) (hz : z^4=10*z^2-1) (nil : t^33=0)
    (base : Fin 4→ℕ) (rem high : QuadraticTimeTapes)
    (checked : ∀ j : Fin 4,quadraticW0R0CrossBLimbCheck j (base j) (rem j) (high j)=true) :
    quadraticTapeRead t z rem=
      (quadraticW0R0Column1 t z).c*(quadraticW0R0Column2 t z).a-
        (quadraticW0R0Column1 t z).a*(quadraticW0R0Column2 t z).c :=
  quadratic_r0_cross_read_of_limb_checks t z hz nil
    quadraticW0C1ClockTape quadraticW0C2StrictRemainder
    quadraticW0C1StrictTape quadraticW0C2ClockRemainder base rem high checked

theorem quadratic_w0_r0_cross_c_read_of_checks (t z : R) (hz : z^4=10*z^2-1) (nil : t^33=0)
    (base : Fin 4→ℕ) (rem high : QuadraticTimeTapes)
    (checked : ∀ j : Fin 4,quadraticW0R0CrossCLimbCheck j (base j) (rem j) (high j)=true) :
    quadraticTapeRead t z rem=
      (quadraticW0R0Column1 t z).a*(quadraticW0R0Column2 t z).b-
        (quadraticW0R0Column1 t z).b*(quadraticW0R0Column2 t z).a :=
  quadratic_r0_cross_read_of_limb_checks t z hz nil
    quadraticW0C1StrictTape quadraticW0C2MassRemainder
    quadraticW0C1MassTape quadraticW0C2StrictRemainder base rem high checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
