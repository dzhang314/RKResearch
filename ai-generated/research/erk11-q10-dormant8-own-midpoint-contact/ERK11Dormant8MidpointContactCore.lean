module

/-! Cleared scalar gates for the own midpoint derivative contact.
No roots are solved and no extra tableau payment is asserted in this file. -/@[expose] public section
namespace RKResearch.ERK11Dormant8MidpointContactCore
open Lean.Grind

theorem ownMidpointAffineAnchor {R : Type} [CommRing R]
    (σ₀ σ₁ q₀ qw xMid : R)
    (hx : 2*σ₁*xMid=2*σ₁*q₀-(σ₁*q₀+σ₀*qw)) :
    2*σ₁*xMid=σ₁*q₀-σ₀*qw := by
  rw [hx]
  grind

theorem derivativeSlopeAtDoubleContact {R : Type} [CommRing R]
    (w qVal qDer pVal pDer fVal fDer xVal xDer hVal hDer : R)
    (hx : xVal=0) (hh : hVal=0)
    (hDiff : qDer-(pDer*fVal+pVal*fDer)=xDer*hVal+xVal*hDer)
    (hValue : w^2*pVal=8*qVal)
    (hfVal : 8*fVal=w^2) (hfDer : 4*fDer=w) :
    w^3*pDer=8*w*qDer-16*qVal := by
  have hD : qDer=pDer*fVal+pVal*fDer := by
    rw [hx,hh] at hDiff
    grind
  calc
    _ = w*(8*fVal)*pDer := by rw [hfVal] <;> grind
    _ = 8*w*(pDer*fVal+pVal*fDer)-2*(w^2*pVal)-
           2*w*pVal*(4*fDer-w) := by grind
    _ = _ := by rw [← hD,hValue,hfDer] <;> grind

theorem chordAtMidpointDoubleContact {R : Type} [CommRing R]
    (w p₀ p₁ qVal qDer m x : R)
    (hValue : w^2*(p₀+p₁*m)=8*qVal)
    (hSlope : w^3*p₁=8*w*qDer-16*qVal) :
    w^3*(p₀+p₁*x)=8*w*qVal+(8*w*qDer-16*qVal)*(x-m) := by
  calc
    _ = w*(w^2*(p₀+p₁*m))+w^3*p₁*(x-m) := by grind
    _ = _ := by rw [hValue,hSlope] <;> grind

theorem exactResultantDegrees :
    126+4*2+4*2+8*105+11*2+11*2+12*6+57*5+1215=(2598:Nat) ∧
    60+2+3+4+4*3+8*105+9+12*2+12*2+12*10+14+15*2+18+36+57*5+1135=(2616:Nat) ∧
    20*68+16*81=(2656:Nat) ∧ 18*67+18*80=(2646:Nat) := by decide

theorem leftReducedOrdinary :
    ((42*33-25 : Int)%47)=45 ∧ ((42*17-18 : Int)%47)=38 ∧
    ((33*18-17*25 : Int)%47)=28 := by decide

theorem rightReducedOrdinary :
    ((29*30-7 : Int)%41)=2 ∧ ((29*17-34 : Int)%41)=8 ∧
    ((30*34-17*7 : Int)%41)=40 := by decide

end RKResearch.ERK11Dormant8MidpointContactCore
#print axioms RKResearch.ERK11Dormant8MidpointContactCore.ownMidpointAffineAnchor
#print axioms RKResearch.ERK11Dormant8MidpointContactCore.derivativeSlopeAtDoubleContact
#print axioms RKResearch.ERK11Dormant8MidpointContactCore.chordAtMidpointDoubleContact
#print axioms RKResearch.ERK11Dormant8MidpointContactCore.exactResultantDegrees
#print axioms RKResearch.ERK11Dormant8MidpointContactCore.leftReducedOrdinary
#print axioms RKResearch.ERK11Dormant8MidpointContactCore.rightReducedOrdinary
