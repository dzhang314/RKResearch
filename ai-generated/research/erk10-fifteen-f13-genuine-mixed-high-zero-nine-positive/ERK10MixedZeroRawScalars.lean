module

public import Init

/-! Two raw coefficient receipts for the genuinely invisible high x=0
branch. Here visible means a nonzero forward clock. -/

@[expose] public section
namespace RKCert.ERK10MixedZeroRawScalars

open Lean
variable {F : Type} [Grind.CommRing F]
set_option maxHeartbeats 0

/-- The x=0 high row is a true y=1 donor. At the first visible K u
read its raw contribution determines the actual nonzero defect. -/
theorem firstVisibleFromHidden (w₀ u₀ k b w v : F)
    (h₀ : 2*u₀= -w₀) (hu : v=k*u₀) (hn : 2*(k*w₀)=b^2*w) :
    4*v= -b^2*w := by
  calc
    4*v=2*k*(2*u₀) := by rw [hu]; grind only
    _= -(2*(k*w₀)) := by rw [h₀]; grind only
    _= -b^2*w := by rw [hn]; grind only

/-- Pairing the actual defect line against both dirt and marked dirt
separates the two invisible directions (zero high clock and one
visible repeated clock) without any score division. -/
theorem independentInvisibleContacts (d₀ dh h u₀ uh : F)
    (split : ∀ a b : F, a*b=0 → a=0 ∨ b=0) (hh : h≠0)
    (ha : d₀*u₀+dh*uh=0) (hb : h*(dh*uh)=0) :
    d₀*u₀=0 ∧ dh*uh=0 := by
  have hq : dh*uh=0 := (split _ _ hb).resolve_left hh
  refine ⟨?_,hq⟩
  calc
    d₀*u₀=d₀*u₀+0 := by grind only
    _=0 := by rw [hq] at ha; exact ha

/-- A scored visible row cannot precede the first visible defect
when the only positive weighted input could be the hidden anchor
and its actual tap to that anchor is zero. -/
theorem visibleBeforeDefectZeroScore (b w q : F)
    (split : ∀ x y : F, x*y=0 → x=0 ∨ y=0)
    (hb : b≠0) (hq : q=0) (hm : 2*q=b^2*w) : w=0 := by
  have hb2 : b^2≠0 := by
    intro hz
    have hk : b*b=0 := by grind only
    exact (split _ _ hk).elim hb hb
  have hp : b^2*w=0 := by rw [← hm,hq]; grind only
  exact (split _ _ hp).resolve_left hb2

end RKCert.ERK10MixedZeroRawScalars

#print axioms RKCert.ERK10MixedZeroRawScalars.firstVisibleFromHidden
#print axioms RKCert.ERK10MixedZeroRawScalars.independentInvisibleContacts
#print axioms RKCert.ERK10MixedZeroRawScalars.visibleBeforeDefectZeroScore
