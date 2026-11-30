module

public import Init

@[expose] public section

/-
The ordinary square is checked on the literal repeated pair and the terminal,
after subtracting the ordinary scalar payout at the unperturbed polynomial.
No division, positivity of ordinary weights, or root claim is used in the
scalar ring identities. The final cancellation requires the stated unit.
-/
namespace ERK11Square
open Lean.Grind

variable {K : Type} [CommRing K]

/-- The contribution left after replacing the old same-clock pair and the
terminal value. The polynomial baseline has already been paid in base. -/
def square (base gu ge gap bu bv bt ht : K) : K :=
  base + bu * ((gu + gap)^2 - gu^2) + bv * ((gu - gap)^2 - gu^2)
    + bt * (ht^2 - ge^2)

/-- The three live modifications above reduce to the frozen scalar numerator.
Here f = ku*(u-y) and ke1 = ke*(1-y). No pivot is divided by. -/
theorem quadraticClear
    (base gu ge gap bu bv bt ht de se f ke1 iu ie : K)
    (hgap : gap*(bu-bv)=de)
    (hend : bt*(ht-ge) = -se)
    (hu : (bu+bv)*f=iu)
    (he : bt*ke1=ie) :
    square base gu ge gap bu bv bt ht * (f*ie) =
      (base + 2*gu*de - 2*ge*se)*f*ie + gap^2*iu*ie + se^2*ke1*f := by
  have first :
      square base gu ge gap bu bv bt ht =
        base + 2*gu*(gap*(bu-bv)) + gap^2*(bu+bv) +
          2*ge*(bt*(ht-ge)) + bt*(ht-ge)^2 := by
    unfold square
    grind
  rw [first, hgap, hend]
  calc
    _ = (base + 2*gu*de - 2*ge*se)*f*ie +
          gap^2*((bu+bv)*f)*ie + (bt*(ht-ge))^2*ke1*f := by
      rw [← he]
      grind
    _ = _ := by rw [hu, hend]; grind

/-- Complement plus the checked signed first-Beta pair split pays the ordinary
mean adjustment. The clock is common, so the same factor appears on both
true physical weights. -/
theorem gapFromComplement
    (g1 y invY gap bu bv pu pv de : K)
    (hunit : y*invY=1)
    (hu : bu*y=pu)
    (hv : bv*y=pv)
    (hs : gap*(pu-pv) = -g1)
    (hd : de*y = -g1) :
    gap*(bu-bv)=de := by
  have h : (gap*(bu-bv))*y=de*y := calc
    _ = gap*(bu*y-bv*y) := by grind
    _ = _ := by rw [hu, hv, hs, hd]
  calc
    _ = ((gap*(bu-bv))*y)*invY := by grind
    _ = _ := by rw [h]; grind

/-- In the actual application hmass is bH=0 after isolating the signed pair
and terminal modifications from the scalar polynomial mean. -/
theorem endFromMass
    (baseMean gap bu bv bt ht ge de se : K)
    (hgap : gap*(bu-bv)=de)
    (hse : se=baseMean+de)
    (hmass : baseMean + gap*(bu-bv) + bt*(ht-ge)=0) :
    bt*(ht-ge)= -se := by
  rw [hgap, ←hse] at hmass
  grind

/-- Once the checked root numerator is zero, a single unit cancels the
product of its true denominators in the ring where the tableau lives. -/
theorem squareOfRoot
    (base gu ge gap bu bv bt ht de se f ke1 iu ie denInv : K)
    (hunit : (f*ie)*denInv=1)
    (hgap : gap*(bu-bv)=de)
    (hend : bt*(ht-ge) = -se)
    (hu : (bu+bv)*f=iu)
    (he : bt*ke1=ie)
    (hroot : (base + 2*gu*de - 2*ge*se)*f*ie + gap^2*iu*ie + se^2*ke1*f=0) :
    square base gu ge gap bu bv bt ht=0 := by
  have h := quadraticClear base gu ge gap bu bv bt ht de se f ke1 iu ie hgap hend hu he
  rw [hroot] at h
  calc
    _ = (square base gu ge gap bu bv bt ht*(f*ie))*denInv := by grind
    _ = _ := by rw [h]; grind

#print axioms quadraticClear
#print axioms gapFromComplement
#print axioms endFromMass
#print axioms squareOfRoot
end ERK11Square

