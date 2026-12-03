module

public import RKCert.ReviewedNative.GradedReflectedWordModel
public import RKCert.ReviewedNative.GradedCutSchedules

@[expose] public section
namespace RKResearch.Certified.Graded.ShiftedWords.Mirror
variable {K : Type*} [Field K] [CharZero K]

def letters (g : K) (e l : List (ℕ×K)) : List (Letter K) :=
  (word (markslots e l) 0 7).map (markCode g)

theorem scale_reverse (g s : K) (e l e' l' : List (ℕ×K))
    (wordEq : reverse (letters g e l)=letters g e' l') (parity : sign (letters g e l)=s) :
    scaleRead 7 g e l=s*scaleRead 7 g e' l' := by
  have m:=model_reverse (letters g e l)
  rw [wordEq,parity] at m
  change 40320*model (letters g e l) 1=s*(40320*model (letters g e' l') 1)
  rw [m]
  ring

end RKResearch.Certified.Graded.ShiftedWords.Mirror
