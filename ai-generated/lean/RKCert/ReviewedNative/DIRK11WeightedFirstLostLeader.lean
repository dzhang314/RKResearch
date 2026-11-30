module

/-! Correct raw/monic gauge and a scale-invariant lost-leader cut. -/@[expose] public section
namespace RKResearch.DIRK11WeightedFirstLostLeader
open Lean.Grind
variable {R : Type} [CommRing R]

/-- A literal raw clock read does not fix the monic leader. -/
theorem raw_first_clock (x w α p u raw : R)
    (hraw : 6*raw=w*x^3)
    (hscale : raw=α*w*x*(x^2+p*x+u)) :
    w*x*(6*α*(x^2+p*x+u)-x^2)=0 := by
  calc
    _ = 6*raw-w*x^3 := by rw [hscale]; grind
    _ = 0 := by rw [hraw]; grind

/-- Correct first-clock affine value with the raw cubic leader retained. -/
theorem scaled_first_affine (α p u b ip : R)
    (hP : 6*α*(1+p+u)=1)
    (hI : 12*ip=3+4*p+6*u)
    (hB : ip=b*(1+p+u)) :
    2*b=1-α*(3+2*p) := by
  calc
    _=2*b*(6*α*(1+p+u)) := by rw [hP]; grind
    _=α*(12*ip) := by rw [hB]; grind
    _=6*α*(1+p+u)-α*(3+2*p) := by rw [hI]; grind
    _=_ := by rw [hP]

/-- Coefficients of the true cubic primitive and weighted rank shape. -/
theorem weighted_first_slope_clear (p u mu ell lam s₂ s₀ : R)
    (hu : u*(p+6)=p^2)
    (hn : 4*(ell+lam)=1)
    (hm : mu*u=lam*s₀)
    (h2 : (4-12*ell)*p+12*mu=12*lam*s₂) :
    12*lam*(p^2*(s₂-p)-(p+6)*s₀)=p^3 := by
  have hne : 4-12*ell=1+12*lam := by
    calc
      _=1+12*lam-3*(4*(ell+lam)-1) := by grind
      _=_ := by rw [hn]; grind
  have hp : p+12*lam*p+12*mu=12*lam*s₂ := by
    calc
      _=(1+12*lam)*p+12*mu := by grind
      _=(4-12*ell)*p+12*mu := by rw [hne]
      _=_ := h2
  have med : 12*lam*(u*(s₂-p)-s₀)=p*u := by
    calc
      _= (12*lam*s₂)*u-12*lam*p*u-12*(lam*s₀) := by grind
      _= (p+12*lam*p+12*mu)*u-12*lam*p*u-12*(mu*u) := by rw [←hm,←hp]
      _=_ := by grind
  calc
    _=12*lam*((u*(p+6))*(s₂-p)-(p+6)*s₀) := by rw [hu]
    _=(12*lam*(u*(s₂-p)-s₀))*(p+6) := by grind
    _=(p*u)*(p+6) := by rw [med]
    _=p*(u*(p+6)) := by grind
    _=_ := by rw [hu]; grind

/-- The first genuine ghost cubic leader, before field cancellation. -/
theorem cubic_leader_clear (p ell c₂ f₃ : R)
    (hc : 10*(2*p+3)*c₂=(8*p+6)*ell-p)
    (hf : f₃=(1+ell)*c₂-ell^2) :
    10*(2*p+3)*f₃=(1-4*ell)*(3*(p+2)*ell-p) := by
  calc
    _=(1+ell)*(10*(2*p+3)*c₂)-10*(2*p+3)*ell^2 := by rw [hf]; grind
    _=_ := by rw [hc]; grind

/-- True degree loss is an independent ordinary coefficient equation. -/
theorem cubic_drop_clock (p ell lam s₂ s₀ l : R)
    (hl : l=p^2*(s₂-p)-(p+6)*s₀)
    (hn : 4*(ell+lam)=1)
    (hp : p^3=12*lam*l)
    (hd : 3*(p+2)*ell=p) :
    (6-p)*p^2*s₂-8*p^3-(36-p^2)*s₀=0 := by
  have ha : 6-p-12*(p+2)*lam=0 := by
    calc
      _=4*(3*(p+2)*ell-p)+3*(p+2)*(1-4*(ell+lam)) := by grind
      _=_ := by rw [hd,hn]; grind
  calc
    _=(6-p)*l-(p+2)*p^3 := by rw [hl]; grind
    _= (6-p-12*(p+2)*lam)*l := by rw [hp]; grind
    _=_ := by rw [ha]; grind

/-- The first ghost has only the fourth tap and its own diagonal. -/
theorem first_ghost_commutator (r t d b c : R)
    (hb : b=t+d) (hC : c=d*b) (hc : c=(r-1)*t) :
    r*(t+r*d)-(t+r^2*d)-d*(t+r*d)=(1-r)*d^2 := by
  calc
    _=(r-1)*t-d*t-r*d^2 := by grind
    _=c-d*t-r*d^2 := by rw [hc]
    _=_ := by rw [hC,hb]; grind

end RKResearch.DIRK11WeightedFirstLostLeader
#print axioms RKResearch.DIRK11WeightedFirstLostLeader.raw_first_clock
#print axioms RKResearch.DIRK11WeightedFirstLostLeader.scaled_first_affine
#print axioms RKResearch.DIRK11WeightedFirstLostLeader.weighted_first_slope_clear
#print axioms RKResearch.DIRK11WeightedFirstLostLeader.cubic_leader_clear
#print axioms RKResearch.DIRK11WeightedFirstLostLeader.cubic_drop_clock
#print axioms RKResearch.DIRK11WeightedFirstLostLeader.first_ghost_commutator
