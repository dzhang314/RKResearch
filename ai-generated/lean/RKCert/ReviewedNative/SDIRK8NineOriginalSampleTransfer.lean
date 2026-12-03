module

public import RKCert.ReviewedNative.SDIRK8NineSquareSampleForms
public import RKCert.ReviewedNative.SDIRK8NineOriginalAffineFit

@[expose] public section

/-! Transfer original scalar identities at small integers without substituting
the physical moment discrepancy by a sample point. The latter may be any
value in the characteristic-zero coefficient field. -/
namespace RKResearch.Certified.Graded.DepthNine.ClosedFiber
open IntegerPolyRootReplay QuadraticPackedRead MarkedQuadrature MarkedQuadrature.NineFit SixAffineProducts OriginalMarkFit
variable {K : Type*} [Field K] [CharZero K]

theorem original_sample {L : Law} {g z : K} (law : holds L g z) (a : Fin 9) (c e : Fin 9→K)
    (f u d m n : Fin 9→Form) (q : Fin 6→Form) (k : ℕ) (T : ℤ)
    (factor : (fun i=>val (f i) g z)=multiplier a c e k)
    (row : val (sampleSum L f u d m n T) g z=val (vectorSample q T) g z) :
    squareTerms late a c e (affine (readVec u g z) (readVec d g z) (T:K))
      (affine (readVec m g z) (readVec n g z) (T:K)) k=
      powerRead (fun i=>val (q i) g z) (T:K) := by
  have actual:=sampleSum_val L f u d m n T g z law
  rw [factor,square_as_six] at actual
  exact actual.symm.trans (row.trans (vectorSample_val q T g z))

theorem original_unit_sample {L : Law} {g z : K} (law : holds L g z) (a b : Fin 5→Form) (f h : Fin 6→Form) (T : ℤ)
    (row : val (twoProducts L a b f h T) g z=val (castP [1]) g z) :
    powerAt (fun i=>val (a i) g z) (T:K)*powerAt (fun i=>val (f i) g z) (T:K)+
      powerAt (fun i=>val (b i) g z) (T:K)*powerAt (fun i=>val (h i) g z) (T:K)=1 := by
  have unit : val (castP [1]) g z=1:=by simp [castP_val,eval]
  exact (twoProducts_val _ _ _ _ _ _ _ _ law).symm.trans (row.trans unit)

end RKResearch.Certified.Graded.DepthNine.ClosedFiber
