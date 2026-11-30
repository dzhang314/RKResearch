module

public import Init

@[expose] public section

namespace RKCert.ReviewedNative.SDIRK8QuadraticReverseActualFourthHoleCore

variable {R : Type u} [Lean.Grind.CommRing R]

theorem original_shared_hole
    (zeroProduct : ∀ a b : R, a*b = 0 → a = 0 ∨ b = 0)
    (b d μ h s t : R) (hb : b ≠ 0) (hd : d ≠ 0) (hμ : μ ≠ 0)
    (hread : b*h*d = μ*t) (hmix : s = t*h) :
    h = 0 ↔ t = 0 ∧ s = 0 := by
  constructor
  · intro h0
    have p : μ*t = 0 := by grind
    have ht := (zeroProduct μ t p).resolve_left hμ
    exact ⟨ht, by grind⟩
  · rintro ⟨ht, _⟩
    have p : (b*h)*d = 0 := by grind
    exact (zeroProduct b h ((zeroProduct _ _ p).resolve_right hd)).resolve_left hb

theorem nonzero_discrepancy (b s q h e : R)
    (hh : h = 0) (he : e ≠ 0)
    (paidSingle : b*(s-q*h) = -e) : b*s = -e ∧ s ≠ 0 := by
  constructor <;> grind

theorem terminal_deflation
    (zeroProduct : ∀ a b : R, a*b = 0 → a = 0 ∨ b = 0)
    (a b k fx fc dx dc : R) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : k*(a*fx)*(b*dc) = 2*(b*fc)*(a*dx)) :
    k*fx*dc = 2*fc*dx := by
  have h0 : (a*b)*(k*fx*dc-2*fc*dx) = 0 := by grind
  have h1 : a*b ≠ 0 := fun hz => (zeroProduct a b hz).elim ha hb
  have h2 := (zeroProduct _ _ h0).resolve_left h1
  grind

#print axioms original_shared_hole
#print axioms nonzero_discrepancy
#print axioms terminal_deflation
end RKCert.ReviewedNative.SDIRK8QuadraticReverseActualFourthHoleCore
