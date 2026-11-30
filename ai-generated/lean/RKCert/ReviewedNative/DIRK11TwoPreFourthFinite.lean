module

/-! Cleared actual fourth/pre-fourth row identities. -/@[expose] public section
namespace RKResearch.DIRK11TwoPreFourthFinite
open Lean.Grind
variable {R : Type} [CommRing R]

/-- The true second pre-fourth diagonal forces 1+ell once
the two actual ghost numbers differ and the first slope is live. -/
theorem pre_fourth_second_diagonal (r q ell d B C : R)
    (hb : B=ell*(r-q)) (hd : C=d*B) (hk : C=(r-q)*(B-d)) :
    (r-q)*((1+ell)*d-B)=0 := by
  calc
    _=d*(ell*(r-q))-(r-q)*(B-d) := by grind
    _=0 := by rw [←hb,←hd,←hk]; grind

/-- The two paid weighted rows give the fourth ratio's exact affine
leader even if a coefficient vanishes at an exceptional clock. -/
theorem fourth_affine_ratio (R₀ I J K O eps H A d gamma : R)
    (low : d*R₀=I+K*gamma)
    (high : d*R₀-J=O*gamma+eps*(H-A*gamma)) :
    (K-O+eps*A)*gamma=J-I+eps*H := by
  have h : I+K*gamma-J=O*gamma+eps*(H-A*gamma) := by
    rw [←low]
    exact high
  calc
    _=(I+K*gamma-J)-(O*gamma+eps*(H-A*gamma))+(J-I+eps*H) := by grind
    _=_ := by rw [h]; grind

/-- Exact fourth marked moment in the two-ghost chronology. -/
theorem fourth_mark (q r p t d u g v : R)
    (low : g=p+t+d*u)
    (mark : v=q^2*p+r^2*t+d*u) :
    v=q^2*g+(r^2-q^2)*t+(1-q^2)*d*u := by
  rw [low,mark]
  grind

/-- The paid quartic commutator with a zero earlier prefix removes the
first live column by the actual K V equation. -/
theorem second_ghost_marked_commutator (q r d u old out : R)
    (actual : old-d^2*u=0) (marked : out=q*old-r*d^2*u) :
    out=(q-r)*d^2*u := by
  rw [marked]
  calc
    _=(q-r)*d^2*u+q*(old-d^2*u) := by grind
    _=_ := by rw [actual]; grind

end RKResearch.DIRK11TwoPreFourthFinite
#print axioms RKResearch.DIRK11TwoPreFourthFinite.pre_fourth_second_diagonal
#print axioms RKResearch.DIRK11TwoPreFourthFinite.fourth_affine_ratio
#print axioms RKResearch.DIRK11TwoPreFourthFinite.fourth_mark
#print axioms RKResearch.DIRK11TwoPreFourthFinite.second_ghost_marked_commutator
