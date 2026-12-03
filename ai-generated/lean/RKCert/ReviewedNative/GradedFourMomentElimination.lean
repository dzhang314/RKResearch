module

public import RKCert.ReviewedNative.GradedFourMinorBezout
public import RKCert.ReviewedNative.GradedPolynomialFiveSlots
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MomentWindow
open TwoSiteSquare Graded.IntegralWord.Delayed.Square
open scoped BigOperators
variable {I K : Type*} [Fintype I] [Field K]

structure SideFit (Q : Bank K) (rev : Bool) (T : Jet K) (g B h j : K) (q : Score K) : Prop where
  scores : PaidScores T g B h j q
  nodes : ShapeReads (Q.hull++[1]) rev g B h j blank
  early : ShapeReads Q.front rev g B h j (if rev then blank else q)
  late : ShapeReads Q.rear rev g B h j (if rev then q else blank)

/-- No normalized reverse tableau enters this implication. For a fixed
forward or reverse slot, the product with its actual weight is retained
on both sides, even when the weight is zero. -/
theorem eliminate {Q : Bank K} {C : FourRows K} {g B D a : K} {c b d e h j : I→K}
    {f r : Slot→I} {T S : Jet K} {u v : Score K} {L M : Triple K}
    (front : Contacts T g B h 1 d (f .origin) (f .left) (f .right) (f .first) (f .second))
    (back : Contacts S g D j b e (r .origin) (r .left) (r .right) (r .first) (r .second))
    (ab : ∀ k,absClock false g (h k)=c k) (ba : ∀ k,absClock true g (j k)=c k)
    (sf : SideFit Q false T g B (h (f .first)) (h (f .second)) u)
    (sr : SideFit Q true S g D (j (r .first)) (j (r .second)) v)
    (cover : ∀ i,(∃ k,i=f k) ∨ (∃ k,i=r k))
    (bline : ∀ i,b i*d i=a*e i)
    (paid : ∀ k,k<8→moment b c k=1/((k+1:ℕ):K))
    (defect : ∀ k,k<4→(∑ i,(b i*d i)*(c i)^k)=0)
    (matrix : Calibrated Q C) (bez : Bezout (coeffMinor C 2) (coeffMinor C 3) L M) : False := by
  have fr (l : Slot) : atSlot (f .origin) (f .left) (f .right) (f .first) (f .second) l=f l:=by cases l <;> rfl
  have re (l : Slot) : atSlot (r .origin) (r .left) (r .right) (r .first) (r .second) l=r l:=by cases l <;> rfl
  have hull (i : I) : eval (c i) (Q.hull++[1])=0:=by
    rcases cover i with ⟨l,rfl⟩|⟨l,rfl⟩
    · simpa only [fr,blank_val] using read_five front ab sf.nodes l
    · simpa only [re,blank_val] using read_five back ba sr.nodes l
  have value (i : I) : b i*(eval (c i) Q.front+a*eval (c i) Q.rear)=b i*d i:=by
    rcases cover i with ⟨l,rfl⟩|⟨l,rfl⟩
    · have x:=read_five front ab sf.early l
      have y:=read_five front ab sf.late l
      have z:=original_five front sf.scores l
      simp only [fr,Bool.false_eq_true,ite_false,blank_val,Pi.one_apply,mul_one] at x y z
      rw [x,y,z,mul_zero,add_zero]
    · have x:=read_five back ba sr.early l
      have y:=read_five back ba sr.late l
      have z:=original_five back sr.scores l
      simp only [re,ite_true,blank_val] at x y z
      rw [x,y,bline,z,zero_add]
      ring
  apply no_four_rows bez a (moment b c 8) (moment b c 9)
  apply paid_residual_rows matrix b c a hull paid
  intro k sm
  refine (Finset.sum_congr rfl (fun i _=>?_)).trans (defect k sm)
  calc
    _ = (b i*(eval (c i) Q.front+a*eval (c i) Q.rear))*(c i)^k := by ring
    _ = _ := by rw [value]

end RKResearch.Certified.MomentWindow
