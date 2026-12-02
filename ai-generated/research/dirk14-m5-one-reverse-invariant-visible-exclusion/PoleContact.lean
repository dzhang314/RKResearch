module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.InvariantPole
open Lean.Grind
variable {K : Type} [CommRing K]

-- These are denominator-free identities for the already established physical sums.
theorem maskPair (a early late : K) (he : early = a) (hl : late = -a)
    (hzero : late = 0) : early = 0 := by grind only

theorem reverseRead (p bw b beta g qw delta v r t : K)
    (hb : b = beta + delta) (hd : p * delta = bw) (hq : qw = p * g)
    (ht : t = v * (bw - p*b) + r * (qw - p*g)) :
    t = -(p*beta*v) := by
  calc
    t = v*(bw-p*b)+r*(qw-p*g) := ht
    _ = -(p*beta*v) + v*(bw-p*delta) := by rw [hb, hq]; grind only
    _ = _ := by rw [←hd]; grind only

theorem singletonResidual (e p g gamma pu beta v tap : K)
    (ht : pu*tap = pu*beta*v + g*gamma)
    (hw : (e-p)*tap = -(p*beta*v)) :
    (e-p)*g*gamma = -(e*pu*beta*v) := by
  calc
    _ = (e-p)*(pu*tap) - (e-p)*(pu*beta*v) := by rw [ht]; grind only
    _ = pu*((e-p)*tap) - (e-p)*(pu*beta*v) := by grind only
    _ = _ := by rw [hw]; grind only

theorem singletonContact (e p n t g gamma pu beta v : K)
    (hn : e*n = t*(e-p)) (hr : (e-p)*g*gamma = -(e*pu*beta*v)) :
    e*(g*n*gamma + pu*beta*v*t) = 0 := by
  calc
    _ = (e*n)*g*gamma + e*pu*beta*v*t := by grind only
    _ = t*((e-p)*g*gamma) + e*pu*beta*v*t := by rw [hn]; grind only
    _ = _ := by rw [hr]; grind only

theorem forwardRatio (e p n m t h : K)
    (hn : e*n = t*(e-p)) (hm : e*m = h*(e-p)) :
    e*(m*t - n*h) = 0 := by
  calc
    _ = (e*m)*t-(e*n)*h := by grind only
    _ = _ := by rw [hm, hn]; grind only

end RKResearch.DIRK14.M5.InvariantPole

#print axioms RKResearch.DIRK14.M5.InvariantPole.maskPair
#print axioms RKResearch.DIRK14.M5.InvariantPole.reverseRead
#print axioms RKResearch.DIRK14.M5.InvariantPole.singletonResidual
#print axioms RKResearch.DIRK14.M5.InvariantPole.singletonContact
#print axioms RKResearch.DIRK14.M5.InvariantPole.forwardRatio
