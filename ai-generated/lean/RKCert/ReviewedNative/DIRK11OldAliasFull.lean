module

/-! Portable cleared scalar gates for the full first-old-number ghost exclusion. -/@[expose] public section
namespace RKResearch.DIRK11OldAliasFull
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Same-number actual ghost and actual pure samples isolate a second flag. -/
theorem paired_sample (a e w g₁ g₂ : R)
    (ghost : a*g₁=0) (pure : a*g₂+e*w=0) :
    g₁*e*w=0 := by
  calc
    g₁*e*w=g₁*(a*g₂+e*w)-(a*g₁)*g₂ := by grind
    _=0 := by rw [pure,ghost]; grind

/-- For two pre-fourth ghosts the formal quadratic coefficient vanishes
over all base rings, not just after taking a good prime. -/
theorem pre_fourth_leader (r b ell Br Bb : R)
    (h₁ : Br=ell*(r-1)) (h₂ : Bb=ell*(b-1)) :
    (b-1)*Br+(1-r)*Bb=0 := by rw [h₁,h₂]; grind

/-- Middle ghost: clear the diagonal but do not invert a stage tap. -/
theorem between_gates (r b B C t g u d D T s Omega : R)
    (hh : (r-1)*d=D) (hc : C=t*g+d*B)
    (hp : B+(b^2-1)*t*u+(r^2-1)*d=T+s*Omega) :
    (r-1)*(C-t*g)-B*D=0 ∧
      B+(b^2-1)*t*u-T-s*Omega+(r+1)*D=0 := by
  constructor
  · rw [hc,←hh]; grind
  · rw [←hh]
    calc
      _=B+(b^2-1)*t*u+(r^2-1)*d-(T+s*Omega) := by grind
      _=0 := by rw [hp]; grind

/-- The adjacent fifth's genuine two taps give its undivided leader row. -/
theorem fifth_tap (a b g g₀ j u u₀ p t d : R)
    (h₁ : g=p+t*u₀+d*u)
    (h₂ : j=t*g₀+d*g)
    (h₃ : j=(a-1)*p+(a-b)*t*u₀) :
    ((a-1)*u*g₀+(1-b)*u₀*g)*d=
      (a-1)*g*g₀+(1-b)*u₀*j-g₀*j := by
  have h₄ : (a-1)*g+(1-b)*t*u₀-j=(a-1)*d*u := by
    rw [h₁,h₃]
    grind
  rw [h₂]
  calc
    ((a-1)*u*g₀+(1-b)*u₀*g)*d =
        g₀*((a-1)*d*u)+(1-b)*u₀*d*g := by grind
    _=_ := by rw [←h₄,h₂]; grind

/-- The paid quadratic primitive remains necessary at singular tap leaders. -/
theorem fifth_primitive_clear (d D L g₀ j g t X T U : R)
    (hd : D*d=L) (ht : g₀*t=j-d*g)
    (read : X+t*T+d*U=0) :
    X*g₀*D+(j*D-L*g)*T+g₀*L*U=0 := by
  have hh : j*D-L*g=D*g₀*t := calc
    j*D-L*g=D*(j-d*g) := by rw [←hd]; grind
    _=D*g₀*t := by rw [←ht]; grind
  calc
    _=(g₀*D)*(X+t*T+d*U) := by rw [hh,←hd]; grind
    _=0 := by rw [read]; grind

end RKResearch.DIRK11OldAliasFull
#print axioms RKResearch.DIRK11OldAliasFull.paired_sample
#print axioms RKResearch.DIRK11OldAliasFull.pre_fourth_leader
#print axioms RKResearch.DIRK11OldAliasFull.between_gates
#print axioms RKResearch.DIRK11OldAliasFull.fifth_tap
#print axioms RKResearch.DIRK11OldAliasFull.fifth_primitive_clear
