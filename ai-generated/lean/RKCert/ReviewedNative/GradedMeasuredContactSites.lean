module

public import RKCert.ReviewedNative.GradedContactSites
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.Square
open TwoSiteSquare
variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]

theorem measured_contacts {r z h Y d : I→K} {g B : K} {s u v i j : I} (ne : i≠j)
    (cov : ∀ l,r l≠0 → l=s ∨ l=u ∨ l=v ∨ l=i ∨ l=j)
    (f : ∀ l,d l=kappa g (h l)*z l+2*Y l) (hs : h s=0)
    (hu : donor g B (h u)=0) (hv : donor g B (h v)=0)
    (ys : Y s=0) (yu : Y u=0) (yv : Y v=0) :
    Contacts (measured r z h Y) g B h z d s u v i j := by
  have atRoot (l : I) (hc : donor g B (h l)=0) (yc : Y l=0) : d l=B*z l:=by
    have eq : kappa g (h l)=B:=by unfold donor at hc;unfold kappa;linear_combination -hc
    rw [f,eq,yc,mul_zero,add_zero]
  have off (l : I) (b : r l≠0) (n : l≠i) (m : l≠j) : h l=0 ∨ donor g B (h l)=0:=by
    rcases cov l b with e|e|e|e|e
    · exact Or.inl (e ▸ hs)
    · exact Or.inr (e ▸ hu)
    · exact Or.inr (e ▸ hv)
    · exact (n e).elim
    · exact (m e).elim
  have sup (l : I) (n : l≠i) (m : l≠j) : r l*Y l=0:=by
    by_cases b : r l=0
    · exact mul_eq_zero_of_left b _
    rcases cov l b with e|e|e|e|e
    · exact mul_eq_zero_of_right _ (e ▸ ys)
    · exact mul_eq_zero_of_right _ (e ▸ yu)
    · exact mul_eq_zero_of_right _ (e ▸ yv)
    · exact (n e).elim
    · exact (m e).elim
  refine ⟨hs,?_,hu,atRoot u hu yu,hv,atRoot v hv yv,
    weighted_corner ne (f i) off sup,weighted_corner ne.symm (f j) (fun l b m n=>off l b n m)
      (fun l m n=>sup l n m)⟩
  rw [f,hs,ys]
  simp [kappa]

end RKResearch.Certified.Graded.IntegralWord.Delayed.Square
