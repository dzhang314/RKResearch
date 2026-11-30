module

/-! Portable denominator-cleared gates for the normalized zero-G fourth chart. -/@[expose] public section
namespace RKResearch.DIRK11ZeroGFourth

open Lean.Grind
variable {R : Type} [CommRing R]

/-- Cleared value at a paid old alias of the double-primitive cubic. -/
theorem double_primitive_gap (x : R) :
    let p := x*(10*x^2-12*x+3)
    let i := x^2*(x-1)*(5*x-3)
    let j := x^3*(x-1)^2
    j*(i+2*(x-1)*p)-(x-1)*i^2=3*x^4*(x-1)^4 := by
  dsimp
  grind

/-- Two actual nonzero input sites: the first later unweighted row. -/
theorem first_ghost_gate (r B C d : R)
    (h₁ : d*B=C) (h₂ : C=(r-1)*(B-d)) :
    C*(B+r-1)-(r-1)*B^2=0 := by grind

/-- Two actual nonzero input sites: the adjacent weighted fifth. -/
theorem adjacent_fifth_gate (a u g j d : R)
    (h₁ : d*g=j) (h₂ : j=(a-1)*(g-d*u)) :
    j*(g+(a-1)*u)-(a-1)*g^2=0 := by grind

/-- The first ghost after the adjacent fifth. No inverse or nonzero premise. -/
theorem first_ghost_tap (r a B C g u p q d : R)
    (hB : B=p+q*u+d)
    (hC : C=q*g+d*B)
    (hK : C=(r-1)*p+(r-a)*q*u) :
    ((r-1)*g+(1-a)*u*B)*d=(r-1)*g*B+(1-a)*u*C-g*C := by
  rw [hC]
  calc
    ((r-1)*g+(1-a)*u*B)*d =
        (r-1)*g*d+(1-a)*u*(q*g+d*B)-(1-a)*u*q*g := by grind
    _ = _ := by
      have hK' : (r-1)*B+(1-a)*q*u-C=(r-1)*d := by rw [hB,hK]; grind
      rw [hC] at hK'
      calc
        (r-1)*g*d+(1-a)*u*(q*g+d*B)-(1-a)*u*q*g =
            g*((r-1)*B+(1-a)*q*u-(q*g+d*B))+
            (1-a)*u*(q*g+d*B)-(1-a)*u*q*g := by rw [hK']; grind
        _ = _ := by grind

/-- The cleared cubic-times-G crossing; retains vanishing tap leaders. -/
theorem cleared_crossing (r a g j d da q C B D NN u Sa gamma Sr : R)
    (ha : g*da=j) (hd : D*d=NN) (hq : g*q=C-d*B)
    (cross : ((1-r)*d^2+(a-1)*(r-a-d-da)*q*u)*Sa*gamma =
              (1-a)*da^2*u*Sr) :
    ((1-r)*NN^2*g^2+(a-1)*((r-a)*D*g-NN*g-D*j)*(C*D-NN*B)*u)*Sa*gamma
        -(1-a)*j^2*u*Sr*D^2=0 := by
  have h₁ : (r-a)*D*g-NN*g-D*j=D*g*(r-a-d-da) := by
    rw [←hd,←ha]
    grind
  have h₂ : C*D-NN*B=D*g*q := calc
    C*D-NN*B=D*(C-d*B) := by rw [←hd]; grind
    _=D*g*q := by rw [←hq]; grind
  calc
    _ = (D^2*g^2)*(((1-r)*d^2+(a-1)*(r-a-d-da)*q*u)*Sa*gamma
                  -(1-a)*da^2*u*Sr) := by
          rw [h₁,h₂,←hd,←ha]
          grind
    _=0 := by rw [cross]; grind

end RKResearch.DIRK11ZeroGFourth

#print axioms RKResearch.DIRK11ZeroGFourth.double_primitive_gap
#print axioms RKResearch.DIRK11ZeroGFourth.first_ghost_gate
#print axioms RKResearch.DIRK11ZeroGFourth.adjacent_fifth_gate
#print axioms RKResearch.DIRK11ZeroGFourth.first_ghost_tap
#print axioms RKResearch.DIRK11ZeroGFourth.cleared_crossing
