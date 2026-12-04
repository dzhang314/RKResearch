module

public import RKCert.ReviewedNative.SDIRK8FourthOccupationSplit
public import RKCert.ReviewedNative.SDIRK8FourthOccupationProjection
import Mathlib.Algebra.Field.ZMod

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive.Occupied

open Polynomial IntegerPolyRootReplay
open RegularClock.FrontClock
local instance : Fact (Nat.Prime 9437) := ⟨prime⟩

theorem reject_site_of_sections {K : Type*} [Field K] [CharZero K] (j : Fin 3) (rev : Bool)
    {n : ℕ} (rows : Fin n→SectionData) (a : ℤ)
    (length : (poleData j).length≤n+1)
    (actual : ((poleData j).getD n 0:F)≠0) (scale : (a:F)≠0)
    (splitCheck : SmallResidue.reduceCoeffs 9437 (poleData j)=
      SmallResidue.reduceCoeffs 9437 (Split337.expandFactors a (List.ofFn (fun k=>(rows k).opening))))
    (sections : ∀k,(carrierPolynomial.map (sectionAt (rows k).opening)).coeff 7≠0 ∧
      IsCoprime (carrierPolynomial.map (sectionAt (rows k).opening))
        ((clockPolynomial rev j).map (sectionAt (rows k).opening)))
    (g u : K) (pole0 : openingPole u j=0) (D0 : Split337.carrier g u=0) :
    rawFourthClockRow rev g u u (1+(j.val:K)*u)≠0 := by
  let roots : Fin n → ℤ := fun i => (rows i).opening
  let r : Fin n → F := fun i => (roots i:F)
  have l : residueMap (polePolynomial j).leadingCoeff≠0 :=
    pole_lead_live j n length actual
  have ca := split_of_coefficients j roots a splitCheck
  have hsplit : (polePolynomial j).map residueMap=C (a:F)*∏i,(X-C (r i)) := ca
  have hsec (i : Fin n) :
      ((carrierPolynomial.map (eval₂RingHom residueMap (r i))).coeff 7≠0) ∧
      IsCoprime (carrierPolynomial.map (eval₂RingHom residueMap (r i)))
        ((clockPolynomial rev j).map (eval₂RingHom residueMap (r i))) := sections i
  let lift := @exclude_of_split_pole K F (Fin n)
    (inferInstance : Field K) (inferInstance : CharZero K)
    (inferInstance : Field F) (inferInstance : Fintype (Fin n))
  let known := lift rev j residueMap l r (a:F) scale
  let complete := known hsplit hsec
  exact complete g u pole0 D0

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive.Occupied
