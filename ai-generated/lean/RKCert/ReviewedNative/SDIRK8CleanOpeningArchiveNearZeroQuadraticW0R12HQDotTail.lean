module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HQDotOne
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Structural width and abstract reads for the remaining stripped
H dot Q limbs. No closed check, exterior scale, or residual fit. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP eval)

def quadraticW0R12HQDotLimbCheck (j : Fin 4) (base : ℕ) (rem high : ZP) : Bool :=
  quadraticDotWidthLimbCheck 31 quadraticW0R12HQLeft quadraticW0R12HQRight j base rem high

theorem quadratic_w0_r12_hq_dot_syntax_width (j : Fin 4) :
    quadraticC1ExprWidth (quadraticR0DotExpr quadraticW0R12HQLeft quadraticW0R12HQRight j)=61 := by
  fin_cases j
  · rfl
  · exact quadratic_w0_r12_hq_dot_one_syntax_width
  · rfl
  · rfl

theorem quadratic_w0_r12_hq_dot_data_width (j : Fin 4) :
    (IntegerPolyRootReplay.Packing.data
      (quadraticR0DotExpr quadraticW0R12HQLeft quadraticW0R12HQRight j)).length≤61 :=
  (quadratic_c1_expr_data_width _).trans (le_of_eq (quadratic_w0_r12_hq_dot_syntax_width j))

theorem quadratic_w0_r12_hq_dot_limb_read {R : Type*} [CommRing R] (t : R)
    (j : Fin 4) (base : ℕ) (rem high : ZP) (nil : t^31=0)
    (checked : quadraticW0R12HQDotLimbCheck j base rem high=true) :
    IntegerPolyRootReplay.Packing.read t
      (quadraticR0DotExpr quadraticW0R12HQLeft quadraticW0R12HQRight j)=eval rem t :=
  quadratic_dot_width_limb_read t 31 quadraticW0R12HQLeft quadraticW0R12HQRight
    j base rem high nil checked

theorem quadratic_w0_r12_hq_dot_read_of_checks {R : Type*} [CommRing R] (t z : R)
    (hz : z^4=10*z^2-1) (nil : t^31=0)
    (base : Fin 4→ℕ) (rem high : QuadraticTimeTapes)
    (checked : ∀ j : Fin 4,quadraticW0R12HQDotLimbCheck j (base j) (rem j) (high j)=true) :
    quadraticTapeRead t z rem=quadraticTimeTapeDot t z quadraticW0R12HQLeft quadraticW0R12HQRight :=
  quadratic_dot_width_read_of_checks t z 31 hz nil
    quadraticW0R12HQLeft quadraticW0R12HQRight base rem high checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
