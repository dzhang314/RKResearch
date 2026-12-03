module

public import RKCert.ReviewedNative.TwoSitePointwiseContact
public import RKCert.ReviewedNative.GradedFiveJetHomogeneity
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.Square
open TwoSiteSquare
variable {I K : Type*} [Field K]

/-- Four scalar clock groups around a true pair of donors. The last two
homogeneous equations retain the unnormalized, possibly zero seed. -/
structure Contacts (T : Jet K) (g B : K) (h z d : I→K) (s u v i j : I) : Prop where
  sourceClock : h s=0
  sourceRead : d s=g^2*z s
  leftClock : donor g B (h u)=0
  leftRead : d u=B*z u
  rightClock : donor g B (h v)=0
  rightRead : d v=B*z v
  first : massCoeff T g B (h i) (h j)*d i=cornerRead T g B (h i) (h j)*z i
  second : massCoeff T g B (h j) (h i)*d j=cornerRead T g B (h j) (h i)*z j

theorem scaled_mass {a : K} {T U : Jet K} (f : ScaledJet a T U) (g B h j : K) :
    massCoeff T g B h j=a*massCoeff U g B h j := by
  unfold massCoeff markRead
  rw [f.moments 1 (by decide),f.moments 2 (by decide),f.moments 3 (by decide),f.moments 4 (by decide)]
  ring

theorem scaled_corner {a : K} {T U : Jet K} (f : ScaledJet a T U) (g B h j : K) :
    cornerRead T g B h j=a*cornerRead U g B h j := by
  unfold cornerRead
  rw [scaled_mass f,f.first,f.second]
  ring

theorem Contacts.lift {T U : Jet K} {g B a : K} {h z d : I→K} {s u v i j : I}
    (c : Contacts U g B h z d s u v i j) (f : ScaledJet a T U) : Contacts T g B h z d s u v i j := by
  refine ⟨c.sourceClock,c.sourceRead,c.leftClock,c.leftRead,c.rightClock,c.rightRead,?_,?_⟩
  · rw [scaled_mass f,scaled_corner f,mul_assoc,c.first,←mul_assoc]
  · rw [scaled_mass f,scaled_corner f,mul_assoc,c.second,←mul_assoc]

end RKResearch.Certified.Graded.IntegralWord.Delayed.Square
