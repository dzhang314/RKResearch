module

/-! Portable gates for all three first-event chronologies of a zero-G fourth. -/@[expose] public section
namespace RKResearch.DIRK11ZeroGFourthFull
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Cramer's rule written without a diagonal or determinant nonzero premise. -/
theorem two_undivided_taps (B C g E H rho t d : R)
    (h₁ : C=g*t+B*d) (h₂ : E=H*t-rho*d) :
    (-g*rho-B*H)*t= -rho*C-B*E ∧
    (-g*rho-B*H)*d=g*E-H*C := by
  rw [h₁,h₂]
  constructor <;> grind

/-- The first same-number factor of the second ghost's lower moment. -/
theorem second_ghost_factor_low (s r B Br C p ell Q D : R)
    (ha : B-Br=ell*(s-r))
    (hq : Q=C-(s-1)*p)
    (hd : D=(s-r)*(B-p)-Q) :
    (s-r)*C-Br*Q-B*D=
      (s-r)*((1+ell)*C-B^2+(B-ell*(s-1))*p) := by
  calc
    _=(s-r)*(C-B*(B-p))+(B-Br)*Q := by rw [hd]; grind
    _=_ := by rw [ha,hq]; grind

/-- The first same-number factor of the second ghost's paid marked moment. -/
theorem second_ghost_factor_mark (s r B C p Q D T sigma Omega : R)
    (hq : Q=C-(s-1)*p)
    (hd : D=(s-r)*(B-p)-Q) :
    (s-r)*(B-T-sigma*Omega)+(r^2-1)*Q+(s^2-1)*D =
      (s-r)*(s^2*B-T-sigma*Omega-(s+r)*C+(r-1)*(s-1)*p) := by
  rw [hd,hq]
  grind

/-- Both once-deflated polynomials still vanish at the actually paid first
ghost. Thus the second same-number factor is structural, not a residue artifact. -/
theorem second_ghost_repeated_root (r B C p d ell T sigma Omega : R)
    (h₁ : C=d*B) (h₂ : C=(r-1)*p) (h₃ : B=p+d)
    (h₄ : T+sigma*Omega=B+(r^2-1)*d) :
    (1+ell)*C-B^2+(B-ell*(r-1))*p=0 ∧
    r^2*B-T-sigma*Omega-(r+r)*C+(r-1)*(r-1)*p=0 := by
  constructor
  · calc
      _=C-B*(B-p)+ell*(C-(r-1)*p) := by grind
      _=0 := by rw [h₂]
                grind
  · calc
      _=(r^2-1)*B-(r^2-1)*d-(r+r)*C+(r-1)*(r-1)*p := by grind
      _=0 := by rw [h₂,h₃]; grind

end RKResearch.DIRK11ZeroGFourthFull
#print axioms RKResearch.DIRK11ZeroGFourthFull.two_undivided_taps
#print axioms RKResearch.DIRK11ZeroGFourthFull.second_ghost_factor_low
#print axioms RKResearch.DIRK11ZeroGFourthFull.second_ghost_factor_mark
#print axioms RKResearch.DIRK11ZeroGFourthFull.second_ghost_repeated_root
