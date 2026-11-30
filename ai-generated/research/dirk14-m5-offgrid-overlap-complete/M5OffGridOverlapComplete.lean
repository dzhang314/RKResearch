module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5OffGridOverlapComplete

open Lean.Grind

variable {R : Type} [CommRing R]

theorem matchAnchoredFirstThree (a h d₁ d₂ d₃ : R)
    (h₂ : d₂-a*d₁=0) (h₃ : d₃-(a+h)*d₂+a*h*d₁=0) :
    d₂=a*d₁ ∧ d₃=a*a*d₁ := by
  have m := congrArg (fun x : R => (a+h)*x) h₂
  grind only

theorem anchoredPolynomialDelta (a ell x₁ x₂ x₃ x₄ x₅ x₆ d₁ d₂ d₃ d₄ d₅ d₆ : R)
    (h₁ : d₁=ell*a) (h₂ : d₂=a*d₁) (h₃ : d₃=a*a*d₁) :
    x₁*d₁+x₂*d₂+x₃*d₃+x₄*d₄+x₅*d₅+x₆*d₆ =
      ell*(x₁*a+x₂*a^2+x₃*a^3+x₄*a^4+x₅*a^5+x₆*a^6) +
      x₄*(d₄-ell*a^4)+x₅*(d₅-ell*a^5)+x₆*(d₆-ell*a^6) := by
  grind only

theorem scalarRepairAbsorbs
    (W L z₄ z₅ z₆ p₄ p₅ p₆ μ₄ μ₅ μ₆ c ph ell pa Γ : R)
    (h : Γ=c*ph+ell*pa+p₄*μ₄+p₅*μ₅+p₆*μ₆) :
    W*(p₄*z₄+p₅*z₅+p₆*z₆)-Γ*(W*L)+(W*L)*ell*pa =
      W*(p₄*(z₄-μ₄*L)+p₅*(z₅-μ₅*L)+p₆*(z₆-μ₆*L))-W*(c*L)*ph := by
  grind only

theorem sourceUpdateBefore (Hi ell x : R) (hz : Hi=0) : Hi*ell*x=0 := by
  grind only

theorem exactCanonicalDegrees :
    (3:Nat)+1=4 ∧ 4+1=5 ∧ 5+1=6 ∧
    1+2=3 ∧ 2+3=5 ∧ 5-4=1 ∧ 4+1=5 ∧ 4+5=9 := by decide

end RKResearch.DIRK14.M5OffGridOverlapComplete

#print axioms RKResearch.DIRK14.M5OffGridOverlapComplete.matchAnchoredFirstThree
#print axioms RKResearch.DIRK14.M5OffGridOverlapComplete.anchoredPolynomialDelta
#print axioms RKResearch.DIRK14.M5OffGridOverlapComplete.scalarRepairAbsorbs
