module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.LowQuadraticSupport

open Lean.Grind
variable {K : Type} [CommRing K]

theorem twoAmplitudeEliminant (a b u v : K) :
    u*(a*u+b*v)-(a*u^2+b*v^2) = b*v*(u-v) := by
  grind only

theorem hermiteNumerator (a t : K) :
    a^3*(2*t-a)*t^4*(5*a-3*t) -
      t^3*(2*a-t)*a^4*(5*t-3*a) = 6*a^3*t^3*(a-t)^3 := by
  grind only

def zeroPoolCases : List (Nat × Nat × Nat) :=
  (List.range 4).flatMap fun z =>
    (List.range 5).flatMap fun r =>
      ((List.range 13).filter (fun d => 1 ≤ z && z ≤ 3 && 2 ≤ r &&
        r == 5-z && 6 ≤ d && r+6 ≤ d && 2*d+1 ≤ 19)).map
        (fun d => (z,r,d))

theorem exactCases : zeroPoolCases = [(2,3,9),(3,2,8),(3,2,9)] := by decide

theorem afterFourthSilence :
    zeroPoolCases.filter (fun m => 2*m.2.2+2 ≤ 19) = [(3,2,8)] := by decide

theorem dirtyAndGhostBudget :
    (19:Nat)-2*8-1=2 ∧ (19:Nat)-2=17 ∧ 2*8+2+2>(19:Nat) := by decide

end RKResearch.DIRK14.LowQuadraticSupport

#print axioms RKResearch.DIRK14.LowQuadraticSupport.twoAmplitudeEliminant
#print axioms RKResearch.DIRK14.LowQuadraticSupport.afterFourthSilence
