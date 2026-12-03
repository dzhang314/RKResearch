module

public import RKCert.ReviewedNative.GradedReflectedWordModel

@[expose] public section
namespace RKResearch.Certified.Graded.ShiftedWords.Mirror
variable {K : Type*} [Field K]

theorem reverse_append (w u : List (Letter K)) :
    reverse (w++u)=reverse u++reverse w := by
  induction w with
  | nil=>simp [reverse]
  | cons a w ih=>cases a <;> simp only [List.cons_append,reverse,ih,List.append_assoc]

theorem sign_append (w u : List (Letter K)) : sign (w++u)=sign w*sign u := by
  induction w with
  | nil=>simp [sign]
  | cons a w ih=>cases a <;> simp only [List.cons_append,sign,ih,neg_mul]

theorem reverse_length (w : List (Letter K)) : (reverse w).length=w.length := by
  induction w with
  | nil=>rfl
  | cons a w ih=>cases a <;> simp only [reverse,List.length_append,List.length_cons,List.length_nil,ih]

end RKResearch.Certified.Graded.ShiftedWords.Mirror
