module

/-! Portable cleared scalar gates for a second old-number ghost alias. -/@[expose] public section
namespace RKResearch.DIRK11OldAliasSecond
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Before any new weighted input, the old alias' real diagonal
forces the 1+ell factor. -/
theorem second_diagonal (ell q B C d : R)
    (hb : B=ell*(1-q)) (hc : C=d*B) (hk : C=(1-q)*(B-d)) :
    (1-q)*((1+ell)*d-B)=0 := by
  calc
    _=d*(ell*(1-q))-(1-q)*(B-d) := by grind
    _=0 := by rw [←hb,←hc,←hk]; grind

/-- The exact cancellation of the apparent quadratic term at the fourth. -/
theorem fourth_affine_leader (b q ell Bb B1 : R)
    (hb : Bb=ell*(b-q)) (h1 : B1=ell*(1-q)) :
    (b-q)*B1+(q-1)*Bb=0 := by rw [hb,h1]; grind

/-- The marked primitive consumes the two actual ghost inputs and the
actual weighted diagonal, regardless of any zero tap. -/
theorem marked_square_read (q b g p t d u v : R)
    (hn : g=p+t+d*u) (hp : v=q^2*p+t+b^2*d*u) :
    v=q^2*g+(1-q^2)*t+(b^2-q^2)*d*u := by
  rw [hn,hp]
  grind

end RKResearch.DIRK11OldAliasSecond
#print axioms RKResearch.DIRK11OldAliasSecond.second_diagonal
#print axioms RKResearch.DIRK11OldAliasSecond.fourth_affine_leader
#print axioms RKResearch.DIRK11OldAliasSecond.marked_square_read
