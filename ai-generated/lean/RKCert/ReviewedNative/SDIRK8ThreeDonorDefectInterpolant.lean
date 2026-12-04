module

public import RKCert.ReviewedNative.SDIRK8PhysicalDonorQuadrature

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor
open CausalFour DelayedRatio Opening Interpolation
variable {I K : Type*} [Field K] [CharZero K]

/-- A denominator-cleared interpolant in the actual shift x. Its values at
0,t,2t encode the original three source-weighted quadratic defects. -/
def scale (t v : K) := 2*t^2*feed v
def constant (g t v : K) := scale t v*g^2
def linearCoef (g t v : K) := t*g^2*(4*feed v*beta v-3*feed v-thirdNumerator v)
def quadraticCoef (g v : K) := g^2*(feed v-2*feed v*beta v+thirdNumerator v)

def fourthU (g t v x : K) := U g (rawBeta g t) x (constant g t v) (linearCoef g t v) (quadraticCoef g v)
def fourthV (g t v x : K) := V g (rawBeta g t) x (scale t v) (linearCoef g t v) (quadraticCoef g v)

variable {M : (I→K)→ₗ[K](I→K)} {h w : I→K} {g t : K} {i₀ i₁ i₂ i₃ : I}

theorem interpolated (P : Window M i₀ i₁ i₂ i₃) (o : Frame.OpeningLaws M h w g t) (v : K)
    (x₀ : h i₀=0) (x₁ : h i₁=t) (x₂ : h i₂=2*t)
    (z₀ : rawDefect M h w g i₀=g^2*w i₀)
    (z₁ : rawDefect M h w g i₁=g^2*beta v*w i₁)
    (z₂ : feed v*rawDefect M h w g i₂=g^2*thirdNumerator v*w i₂) :
    rawDefect M h w g i₃*fourthV g t v (h i₃)=w i₃*fourthU g t v (h i₃) := by
  apply fourth P o (scale t v) (constant g t v) (linearCoef g t v) (quadraticCoef g v)
  · change _=constant g t v*w i₀+linearCoef g t v*(h i₀*w i₀)+quadraticCoef g v*(h i₀*(h i₀*w i₀))
    rw [x₀,z₀];unfold constant;ring
  · change _=constant g t v*w i₁+linearCoef g t v*(h i₁*w i₁)+quadraticCoef g v*(h i₁*(h i₁*w i₁))
    rw [x₁,z₁];unfold constant linearCoef quadraticCoef scale;ring
  · change _=constant g t v*w i₂+linearCoef g t v*(h i₂*w i₂)+quadraticCoef g v*(h i₂*(h i₂*w i₂))
    rw [x₂];unfold constant linearCoef quadraticCoef scale
    linear_combination 2*t^2*z₂

/-- The statement uses only an actual orientation's opening laws and zero
third-site delayed head. No fourth clock or nonzero fourth weight is assumed. -/
theorem from_head (P : Window M i₀ i₁ i₂ i₃) (o : Frame.OpeningLaws M h w g t)
    (ng : g≠0) (nt : t≠0) (x₀ : h i₀=0) (x₁ : h i₁=t) (x₂ : h i₂=2*t)
    (head : rawHead M h w g t i₂=0) :
    rawDefect M h w g i₃*fourthV g t (t/g) (h i₃)=w i₃*fourthU g t (t/g) (h i₃) := by
  let v:=t/g
  have tv : g*v=t:=by dsimp [v];field_simp
  have first:=weighted_opening P ng nt x₁ x₂ o.seed head
  have samples:=three P g v h w x₀ (x₁.trans tv.symm) (by rw [tv];exact x₂) o.seed
    (by rw [tv];exact first)
  exact interpolated P o v x₀ x₁ x₂ samples.1 samples.2.1 samples.2.2

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor
