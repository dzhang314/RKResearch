module

public import SDIRKSevenQuarticHitReceipt

@[expose] public section

/-! # Exact padded coefficient reads of only the two origin slopes -/
namespace RKResearch.Certified.MixedQuarticHits

def strideNat (second : Bool) : Nat := if second then 2 else 1

def slopeRow (second : Bool) : HeadRow :=
  if second then originHeadRows[1]'(by decide) else originHeadRows[0]'(by decide)

def padU (n : Nat) (p : UPoly) : UPoly := p++List.replicate (n-p.length) 0

def payU (j : Nat) : BPoly → List Int → UPoly
  | [],_ | _,[] => []
  | a::as,k::ks => uadd (List.replicate j 0++uscale k a) (payU (j+1) as ks)

def weight420 : List Int := [420,210,140,105,84,70,60]

def slopeVPoly (second : Bool) : BPoly :=
  (nodal3 (fixed3 (strideNat second)).tail).map (uscale 3)

def slopeCPoly (second : Bool) : BPoly :=
  let f := nodal3 (fixed3 (strideNat second))
  badd ([]::f) (f.map (uscale (-3)))

theorem slope_widths (second : Bool) :
    (slopeVPoly second).length≤weight420.length ∧
      (slopeCPoly second).length≤weight420.length := by cases second <;> decide +kernel

theorem slope_paid_coeffs (second : Bool) :
    (originAffines (strideNat second)).2 =
      uadd (payU 0 (slopeVPoly second) weight420)
        (uscale (-1) (payU 0 (slopeCPoly second) weight420)) := by
  cases second <;> decide +kernel

theorem slope_padded_division (second : Bool) :
    let r := slopeRow second
    padU 10 (originAffines (strideNat second)).2 =
      padU 10 (uadd (umul (quartic (strideNat second)) r.linearQuotient) r.linearRem) := by
  cases second <;> decide +kernel

theorem slope_padded_bezout (second : Bool) :
    let r := slopeRow second
    padU 10 (uadd (umul r.bezoutF (quartic (strideNat second))) (umul r.bezoutR r.linearRem)) =
      padU 10 [r.constant] := by
  cases second <;> decide +kernel

theorem slope_constant_ne (second : Bool) : (slopeRow second).constant≠0 := by
  cases second <;> decide +kernel

#print axioms slope_paid_coeffs
#print axioms slope_padded_division
#print axioms slope_padded_bezout

end RKResearch.Certified.MixedQuarticHits
end
