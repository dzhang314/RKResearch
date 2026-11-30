module

/-! Cleared scalar bridges for the one-foreign, early ordinary alias. -/@[expose] public section
namespace RKResearch.DIRK11EarlyAliasCardinal

open Lean.Grind
variable {R : Type} [CommRing R]

/-- At the fourth true weight, the reconstructed quadratic is f0 + c*l.
The two early shadow values need not include the numerical pivot. -/
theorem reconstruction (c h u f0 l inv : R)
    (read : c*h = u*(f0+c*l)) (unit : (h-u*l)*inv = 1) :
    c = (u*f0)*inv := by
  have p : c*(h-u*l) = u*f0 := by grind
  calc
    c = c*((h-u*l)*inv) := by rw [unit]; grind
    _ = (c*(h-u*l))*inv := by grind
    _ = (u*f0)*inv := by rw [p]

/-- Eliminate the physical alias without assuming either tap is a unit. -/
theorem eliminate_alias (ua ub va vb gamma : R)
    (ha : ua + gamma*va = 0) (hb : ub + gamma*vb = 0) :
    ua*vb-ub*va=0 := by
  have h1 : ua=-(gamma*va) := by grind
  have h2 : ub=-(gamma*vb) := by grind
  rw [h1,h2]
  grind

/-- Clearing the diagonal carrier against the actual pure fourth output.
The ring lemma only uses inverses of the live clock difference and input. -/
theorem postdiagonal (j d g t p psi xi theta ti pi : R)
    (h1 : j = d*g) (h2 : j = t*(g-d*p))
    (h3 : j = psi*g + xi*p) (hd : d = theta*t)
    (tu : t*ti=1) (pu : p*pi=1) :
    t^2*theta^2-t*psi*theta-xi*(1-theta)=0 := by
  have a : t*((1-theta)*g) = t*(theta*t*p) := by grind
  have b : (1-theta)*g = theta*t*p := calc
    (1-theta)*g = ti*(t*((1-theta)*g)) := by grind
    _ = ti*(t*(theta*t*p)) := by rw [a]
    _ = theta*t*p := by grind
  have c : (theta*t-psi)*g = xi*p := by grind
  have e : p*(t^2*theta^2-t*psi*theta-xi*(1-theta)) = 0 := calc
    p*(t^2*theta^2-t*psi*theta-xi*(1-theta)) =
        (theta*t-psi)*(theta*t*p)-(xi*p)*(1-theta) := by grind
    _ = (theta*t-psi)*((1-theta)*g)-(xi*p)*(1-theta) := by rw [b]
    _ = ((theta*t-psi)*g)*(1-theta)-(xi*p)*(1-theta) := by grind
    _ = 0 := by rw [c]; grind
  calc
    t^2*theta^2-t*psi*theta-xi*(1-theta) =
        pi*(p*(t^2*theta^2-t*psi*theta-xi*(1-theta))) := by grind
    _ = 0 := by rw [e]; grind

/-- Correcting the fourth row by its own literal diagonal changes every
head cardinal evaluation, not just the numerical alias. -/
theorem corrected_cardinal (moment tap k d self ownInv : R)
    (read : moment = tap*k + d*self) (unit : k*ownInv=1) :
    tap = (moment-d*self)*ownInv := by
  have h : tap*k = moment-d*self := by grind
  calc
    tap = (tap*k)*ownInv := by grind
    _ = (moment-d*self)*ownInv := by rw [h]

end RKResearch.DIRK11EarlyAliasCardinal
#print axioms RKResearch.DIRK11EarlyAliasCardinal.reconstruction
#print axioms RKResearch.DIRK11EarlyAliasCardinal.eliminate_alias
#print axioms RKResearch.DIRK11EarlyAliasCardinal.postdiagonal
#print axioms RKResearch.DIRK11EarlyAliasCardinal.corrected_cardinal
