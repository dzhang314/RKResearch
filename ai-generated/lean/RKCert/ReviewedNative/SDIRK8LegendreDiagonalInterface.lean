module

public import RKCert.ReviewedNative.SDIRK8LegendreDiagonalTransport
public import RKCert.ReviewedNative.SDIRK8LegendreDiagonalDegree

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre
open IntegerPolyRootReplay IntegerPolyRootReplay.DiagonalGrid RegularClock.KroneckerSource
open Tensor Expressions
variable {K : Type*} [Field K] [CharZero K]

theorem identity_of_grid (g u v : K) (rows : ∀i:Fin 23,
    Kronecker.value u v (slice (i.val:ℤ) left)=Kronecker.value u v (slice (i.val:ℤ) (right coefficients))) :
    rawCofactor g u v=1024*g^6*(u-v)*guard u*guard v*tensorValue g (u+v) (u*v) coefficients := by
  have h:=all_of_slices (n:=22) left (right coefficients) physical_degree.le target_degree.le u v rows g
  rw [physical_value,target_value] at h
  exact h

/-- Cancel only original-field factors. If the ratios coincide, the raw
equation asserts nothing about the primitive second valuation input. -/
theorem primitive_of_identity {g u v : K} (ng : g≠0) (different : u≠v) (hu : guard u≠0) (hv : guard v≠0)
    (rankFree : rawCofactor g u v=0)
    (identity : rawCofactor g u v=1024*g^6*(u-v)*guard u*guard v*tensorValue g (u+v) (u*v) coefficients) :
    tensorValue g (u+v) (u*v) coefficients=0 := by
  rw [rankFree] at identity
  apply (mul_eq_zero.mp identity.symm).resolve_left
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ng))
    (sub_ne_zero.mpr different)) hu) hv

end RKResearch.Certified.Graded.DepthNine.Legendre
