module

public import RKCert.ReviewedNative.SDIRK8SevenNodalQ0
public import RKCert.ReviewedNative.SDIRK8SevenNodalQ1
public import RKCert.ReviewedNative.SDIRK8SevenNodalQ2
public import RKCert.ReviewedNative.SDIRK8SevenNodalNormUnit

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Seven
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing
open RKCert.Portable.SDIRK8DepthSevenRealDiagonals

/-- No extension can contain a physical choice of the omitted root.
The inverse is certified inside the original abstract cubic algebra. -/
theorem seven_nodal_impossible {I K : Type*} [Field K] [CharZero K] [Fintype I] {b c : I→K} {g z : K}
    (quad : HasQuadratureOrder 8 b c) (rt : eval d42 g=0) (cb : OmittedCubicNorm.cubic z=0)
    (sites : ∀ i,b i≠0 → c i^2-(8-z)*g*c i+(z^2-7*z+10)*g^2=0 ∨
      (carrierScale:K)*c i∈slots.map (ordinary g)) : False := by
  have q:=original_q g z quad sites
  rw [q0read g rt,q1read g rt,q2read g rt] at q
  have p : (qScale:K)*(eval r0 g+eval r1 g*z+eval r2 g*z^2)=0:=by linear_combination q
  have pos : (qScale:K)≠0:=by exact_mod_cast (by decide : qScale≠0)
  exact reduced_norm_ne g rt (OmittedCubicNorm.norm_zero cb ((mul_eq_zero.mp p).resolve_left pos))

end RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Seven
