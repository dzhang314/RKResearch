module

/-! Actual anchored clean-row cutoff and the inverse-free K3 scalar gates. -/@[expose] public section
namespace RKResearch.DIRK11WeightedFirstK3
open Lean.Grind
variable {R : Type} [CommRing R]

/-- An anchored row with only 0,1,v as possible donor numbers
cannot pay all four positive-power primitives. The weight at zero
is deliberately absent, and either other weight may initially be zero. -/
theorem one_extra_clock_impossible (v w t : R)
    (h₁ : 2*(w+t*v)=1)
    (h₂ : 3*(w+t*v^2)=1)
    (h₃ : 4*(w+t*v^3)=1)
    (h₄ : 5*(w+t*v^4)=1) :
    (1:R)=0 := by
  have nod₀ : 3*(4*(w+t*v^3))-4*(1+v)*(3*(w+t*v^2))+6*v*(2*(w+t*v))=0 := by
    clear h₁ h₂ h₃ h₄
    grind
  have nod₁ : 12*(5*(w+t*v^4))-15*(1+v)*(4*(w+t*v^3))+20*v*(3*(w+t*v^2))=0 := by
    clear h₁ h₂ h₃ h₄
    grind
  rw [h₁,h₂,h₃] at nod₀
  rw [h₂,h₃,h₄] at nod₁
  clear h₁ h₂ h₃ h₄
  have hv₀ : 2*v=1 := by
    calc
      _=(3-4*(1+v)+6*v)+1 := by grind
      _=_ := by grind
  have hv₁ : 5*v=3 := by
    calc
      _=(12-15*(1+v)+20*v)+3 := by grind
      _=_ := by grind
  calc
    (1:R)=2*(5*v)-5*(2*v) := by rw [hv₀,hv₁]; grind
    _=0 := by grind

/-- Multiply the third-marked ghost interpolant by the actual
four-sample ratio fit and use the four independent primitive reads.
The resulting low-rank expression is affine in the sum and product
of the first two ghost numbers. -/
theorem reduced_three_ghost_product
    (x σ π Λ B C tb Pg M ν H IP IIP IR κ : R)
    (hl : Λ*Pg=M-ν*H)
    (hb : B*Pg=IP)
    (hc : C*Pg=IIP)
    (ht : tb*Pg=-κ*IR) :
    ((x+σ)*Λ-(x*σ+π)*(x*B-C)+x*π*B+(1-x)*(1-σ+π)*tb)*Pg =
      (x+σ)*(M-ν*H)-x*σ*(x*IP-IIP)+π*IIP-κ*(1-x)*(1-σ+π)*IR := by
  calc
    _=(x+σ)*(Λ*Pg)-(x*σ+π)*(x*(B*Pg)-C*Pg)+x*π*(B*Pg)
        +(1-x)*(1-σ+π)*(tb*Pg) := by
      clear hl hb hc ht
      grind
    _=_ := by rw [hl,hb,hc,ht]; grind

/-- The actual second ghost has both the affine and the quadratic read.
No inverse of either read's leader is needed. -/
theorem affine_quadratic_residual (s e₀ e₁ q₀ q₁ q₂ : R)
    (he : e₀+e₁*s=0)
    (hq : q₀+q₁*s+q₂*s^2=0) :
    q₀*e₁^2-q₁*e₀*e₁+q₂*e₀^2=0 := by
  have h : e₀=-(e₁*s) := by grind
  calc
    _=e₁^2*(q₀+q₁*s+q₂*s^2) := by
      rw [h]
      clear h he hq
      grind
    _=0 := by rw [hq]; grind

end RKResearch.DIRK11WeightedFirstK3
#print axioms RKResearch.DIRK11WeightedFirstK3.one_extra_clock_impossible
#print axioms RKResearch.DIRK11WeightedFirstK3.reduced_three_ghost_product
#print axioms RKResearch.DIRK11WeightedFirstK3.affine_quadratic_residual
