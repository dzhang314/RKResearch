module

public import RKCert.ReviewedNative.GradedDonorPolynomialRead

@[expose] public section
namespace RKResearch.Certified.MomentWindow
open TwoSiteSquare Graded.IntegralWord.Delayed.Square
variable {I K : Type*} [Field K]

inductive Slot where | origin | left | right | first | second

def atSlot {X : Type*} (s u v i j : X) : Slot→X
  | .origin=>s | .left=>u | .right=>v | .first=>i | .second=>j
def valueAt (q : Score K) : Slot→K:=atSlot q.source q.donor q.donor q.first q.second

theorem read_five {T : Jet K} {g B : K} {h z d c : I→K} {s u v i j : I} {rev : Bool}
    (H : Contacts T g B h z d s u v i j) (ab : ∀ k,absClock rev g (h k)=c k)
    {f : List K} {q : Score K} (fit : ShapeReads f rev g B (h i) (h j) q) (l : Slot) :
    eval (c (atSlot s u v i j l)) f=valueAt q l := by
  rw [←ab]
  cases l with
  | origin=>simpa only [atSlot,H.sourceClock,valueAt] using fit.source
  | left=>exact fit.at_root _ H.leftClock
  | right=>exact fit.at_root _ H.rightClock
  | first=>exact fit.first
  | second=>exact fit.second

theorem original_five {T : Jet K} {g B : K} {h z d : I→K} {s u v i j : I}
    (H : Contacts T g B h z d s u v i j) {q : Score K} (vfit : PaidScores T g B (h i) (h j) q)
    (l : Slot) : d (atSlot s u v i j l)=valueAt q l*z (atSlot s u v i j l) := by
  cases l with
  | origin=>simpa only [atSlot,valueAt,vfit.source] using H.sourceRead
  | left=>simpa only [atSlot,valueAt,vfit.donor] using H.leftRead
  | right=>simpa only [atSlot,valueAt,vfit.donor] using H.rightRead
  | first=>exact recover_weighted vfit.leftUnit vfit.leftFit H.first
  | second=>exact recover_weighted vfit.rightUnit vfit.rightFit H.second

theorem blank_val (l : Slot) : valueAt (blank : Score K) l=0:=by cases l <;> rfl

end RKResearch.Certified.MomentWindow
