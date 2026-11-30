module

/-! No singular endpoint hull or two-state pivot in the midpoint test. -/@[expose] public section
namespace RKResearch.ERK11Dormant8EndpointMidpointsArithmetic
open Lean.Grind

theorem endpointAttachedSingletonCancels {R : Type} [CommRing R]
    (e q k p bEnd bAlias : R) (h : bAlias*q=k*p^2) :
    e*bEnd*q+e*bAlias*q-e*k*p^2=e*bEnd*q := by
  calc
    _ = e*bEnd*q+e*(bAlias*q)-e*(k*p^2) := by grind
    _ = _ := by rw [h] <;> grind

theorem leftMidpointAliasOrdinaryScores :
    ((57*9-8 : Int)%59)=33 ∧ ((57*6-28 : Int)%59)=19 ∧
    ((9*28-6*8 : Int)%59)=27 := by decide

theorem rightMidpointAliasOrdinaryScores :
    ((14*33-0 : Int)%43)=32 ∧ ((14*34-42 : Int)%43)=4 ∧
    ((33*42-34*0 : Int)%43)=10 := by decide

end RKResearch.ERK11Dormant8EndpointMidpointsArithmetic
#print axioms RKResearch.ERK11Dormant8EndpointMidpointsArithmetic.endpointAttachedSingletonCancels
#print axioms RKResearch.ERK11Dormant8EndpointMidpointsArithmetic.leftMidpointAliasOrdinaryScores
#print axioms RKResearch.ERK11Dormant8EndpointMidpointsArithmetic.rightMidpointAliasOrdinaryScores
