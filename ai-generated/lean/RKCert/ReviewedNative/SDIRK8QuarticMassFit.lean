module

public import RKCert.ReviewedNative.SDIRK8SourceQuarticCoordinates
public import RKCert.ReviewedNative.FiveSiteCubicInterpolation

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
open ClockPolynomialMoments FiveSiteCardinal
variable {K : Type*} [Field K]

def J (g : K) (j : ℕ) :=
  (((j+3:ℕ):K))⁻¹-4*g*(((j+2:ℕ):K))⁻¹+2*g^2*(((j+1:ℕ):K))⁻¹

theorem quartic_integral (g a B : K) (j : ℕ) :
    integral (quarticCoeffs g a B) j=J g (j+2)-a*J g (j+1)+B*J g j := by
  dsimp only [integral,ClockPolynomialMoments.read,quarticCoeffs,J]
  ring

theorem recover_sum {x r m : Fin 5→K} {p : Fin 4→K} {g a B base l t : K}
    (fit : ∀ i,cubicValue p (x i)=r i*(l+t*x i))
    (c0 : fourRead p (J g)=0) (c1 : fourRead p (fun i=>J g (i+1))=1)
    (c2 : fourRead p (fun i=>J g (i+2))=base)
    (mom : ∀ i,i≤3→moment m x i=integral (quarticCoeffs g a B) i)
    (signed : ∀ i,i≤1→moment (fun j=>m j*r j) x i=0) : a=base := by
  have ker:=zero_cubic_read fit signed
  change p 0*moment m x 0+p 1*moment m x 1+p 2*moment m x 2+p 3*moment m x 3=0 at ker
  rw [mom 0 (by decide),mom 1 (by decide),mom 2 (by decide),mom 3 (by decide)] at ker
  simp only [quartic_integral] at ker
  unfold fourRead at c0 c1 c2
  linear_combination -ker+c2-a*c1+B*c0

theorem affine_mass_moments (x m n : Fin 5→K) (B : K) (k : ℕ) :
    moment (fun i=>m i+B*n i) x k=moment m x k+B*moment n x k := by
  unfold moment
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem recover_masses {x r m m0 m1 : Fin 5→K} {p : Fin 4→K} {g a B t : K}
    (distinct : Function.Injective x) (fit : ∀ i,(x i)^4+cubicValue p (x i)=t*r i)
    (mom : ∀ k,k≤3→moment m x k=integral (quarticCoeffs g a B) k)
    (signed : moment (fun i=>m i*r i) x 0=0)
    (c0 : ∀ k,k≤3→moment m0 x k=J g (k+2)-a*J g (k+1)) (s0 : moment (fun i=>m0 i*r i) x 0=0)
    (c1 : ∀ k,k≤3→moment m1 x k=J g k) (s1 : moment (fun i=>m1 i*r i) x 0=0) :
    m=fun i=>m0 i+B*m1 i := by
  apply unique_quartic_read distinct fit
  · intro k hk
    rw [mom k hk,quartic_integral,affine_mass_moments,c0 k hk,c1 k hk]
  · simp only [moment,pow_zero,mul_one] at signed s0 s1
    rw [signed]
    have eq : (∑ i,(m0 i+B*m1 i)*r i)=(∑ i,m0 i*r i)+B*∑ i,m1 i*r i:=by
      rw [Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [eq,s0,s1,mul_zero,zero_add]

end RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
