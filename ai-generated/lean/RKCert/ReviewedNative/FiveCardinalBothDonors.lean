module

public import RKCert.ReviewedNative.FiveCardinalDonorProduct

@[expose] public section
namespace RKResearch.Certified.FiveCardinal
open MomentWindow
variable {K : Type*} [Field K]

def swap : Slot→Slot
  | .left=>.right | .right=>.left | i=>i

theorem sample_swap (m : Slot→K) (X Z t v : K) (k : ℕ) :
    sample (m ∘ swap) (sites X Z v t) k=sample m (sites X Z t v) k := by
  simp only [sample,total,sites,atSlot,Function.comp_apply,swap]
  abel

theorem Paid.swap {X Z t v : K} {m n q : Slot→K} {W V : ℕ→K} {a d : K} (p : Paid X Z t v m n q W V a d) :
    Paid X Z v t (m ∘ FiveCardinal.swap) (n ∘ FiveCardinal.swap) (q ∘ FiveCardinal.swap) W V a d := by
  refine ⟨fun k h=>?_,fun k h=>?_,?_,?_⟩
  · rw [sample_swap,p.full k h]
  · rw [sample_swap,p.part k h]
  · rw [sample_swap,p.sq0]
  · rw [sample_swap,p.sq1]

/-- Both residuals are evaluated at separate original donor rows. The
same fixed ratios and square moments are used on both sides. -/
theorem both_original_donors {X Z t v : K} {m n q : Slot→K} {W V : ℕ→K} {K0 K1 k1 : K}
    (p : Paid X Z t v m n q W V K0 K1) (c inv : Site→K) (u : K→K)
    (h : n .first=k1*m .first) (qh : ∀ i,q (atFixed i)=c i*m (atFixed i))
    (dh : ∀ i,inv i*Fi X Z i (label X Z i)=1)
    (left : q .left*n .left=u t*(m .left)^2)
    (right : q .right*n .right=u v*(m .right)^2) :
    residual W V K0 K1 X Z t v k1 (u t) c inv=0 ∧
    residual W V K0 K1 X Z v t k1 (u v) c inv=0 := by
  refine ⟨original_donor_product p c inv k1 (u t) h qh dh left,?_⟩
  apply original_donor_product p.swap c inv k1 (u v) h _ dh right
  intro i
  cases i with
  | zero=>exact qh .zero
  | first=>exact qh .first
  | second=>exact qh .second

end RKResearch.Certified.FiveCardinal
