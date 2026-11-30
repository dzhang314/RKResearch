module

/-! Exact denominator-cleared anchor in the two-pre-fourth ghost chart. -/@[expose] public section
namespace RKResearch.DIRK11TwoPreFourthAnchor
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Retains the affine calibration before the marked fourth row;
no divisions or implicit genericity are needed. -/
theorem marked_fourth_cleared
    (q r Br Rb Cg Ng Ug Gg Jg Dg gamma u g j d t M T : R)
    (hgamma : Cg*gamma=Ng)
    (hu : Cg*u=Ug) (hg : Cg*g=Gg) (hj : Cg*j=Jg)
    (hd : Rb*Cg*d=Dg)
    (hn : j=t*Br+d*g)
    (hm : q^2*g+(r^2-q^2)*t+(1-q^2)*d*u+M-T*gamma=0) :
    q^2*Gg*Br*Rb*Cg+(r^2-q^2)*(Jg*Rb*Cg-Dg*Gg)
      +(1-q^2)*Dg*Ug*Br+M*Br*Rb*Cg^2-T*Ng*Br*Rb*Cg=0 := by
  calc
    _=Br*Rb*Cg^2*(q^2*g+(r^2-q^2)*t+(1-q^2)*d*u+M-T*gamma) := by
      rw [←hgamma,←hu,←hg,←hj,←hd,hn]
      grind
    _=0 := by rw [hm]; grind

/-- Two true pre-fourth roots allow production of the common actual
Z(x)-shape for the marked derivative. -/
theorem marked_ghost_shape (q r ell d B power : R)
    (hb : B=(1+ell)*d)
    (hmark : power=q^2*B+(r^2-q^2)*d) :
    power=(r^2+ell*q^2)*d := by rw [hmark,hb]; grind

end RKResearch.DIRK11TwoPreFourthAnchor
#print axioms RKResearch.DIRK11TwoPreFourthAnchor.marked_fourth_cleared
#print axioms RKResearch.DIRK11TwoPreFourthAnchor.marked_ghost_shape
