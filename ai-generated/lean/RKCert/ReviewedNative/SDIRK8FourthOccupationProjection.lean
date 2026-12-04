module

public import RKCert.ReviewedNative.SDIRK8FourthOccupationPolynomials

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive.Occupied

open Polynomial RKResearch.Certified.Graded.NativePencilProjection
open RegularClock.FrontClock

/-- The local coprimality conclusions lift an exclusion without
choosing any reduction of the actual diagonal or opening. -/
theorem exclude_of_split_pole {K k I : Type*} [Field K] [CharZero K] [Field k] [Fintype I]
    (rev : Bool) (j : Fin 3) (q : ℤ→+*k) (lc : q (polePolynomial j).leadingCoeff≠0)
    (root : I→k) (a : k) (live : a≠0)
    (split : (polePolynomial j).map q=C a*∏i,(X-C (root i)))
    (sections : ∀i,((carrierPolynomial.map (eval₂RingHom q (root i))).coeff 7≠0) ∧
      IsCoprime (carrierPolynomial.map (eval₂RingHom q (root i)))
        ((clockPolynomial rev j).map (eval₂RingHom q (root i))))
    (g u : K) (pole0 : openingPole u j=0) (D0 : Split337.carrier g u=0) :
    rawFourthClockRow rev g u u (1+(j.val:K)*u)≠0 := by
  have p0 : zEval u (polePolynomial j)=0 := (pole_read u j).trans pole0
  have d0 : tEval u g carrierPolynomial=0 := (carrier_read u g).trans D0
  have h : tEval u g (clockPolynomial rev j)≠0 :=
    no_common_root_from_split_fibres (polePolynomial j) carrierPolynomial
      (clockPolynomial rev j) q lc root a live split 7 carrier_degree (by decide)
      (fun i=>(sections i).1) (fun i=>(sections i).2) u g p0 d0
  exact fun zero=>h ((clock_read u g rev j).trans zero)

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive.Occupied
