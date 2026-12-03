module

public import RKCert.ReviewedNative.SDIRK8AcceleratedWordActions

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.Accelerated
open ShiftedWords ShiftedProbes CubicReads
open scoped Matrix
variable {K : Type*} [Field K]

/-- The four terms keep both acceleration coefficients homogeneous.
The reflected centered clock has the opposite sign in the original
chronological reading. -/
def trace (g t u : K) (w : List (Letter K)) :=
  (-slope g u)*(slope g t*model (frontMark g t++(w++dualMark g u)) 1-
    feedCoefficient g t*model (twiceHop g++(w++dualMark g u)) 1)-
    feedCoefficient g u*(slope g t*model (frontMark g t++(w++twiceHop g)) 1-
    feedCoefficient g t*model (twiceHop g++(w++twiceHop g)) 1)

variable [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}

theorem paid_sandwich (o : HasOrder 8 A b) (a w u : List (Letter K))
    (pay : 1+a.length+w.length+u.length≤8) :
    reading A b u (run A w (run A a 1))=model (a++(w++u)) 1 := by
  rw [←read_append_run A b w,←read_append_run A b a]
  apply reading_one o
  simp only [List.length_append]
  omega

theorem trace_true (o : HasOrder 8 A b) (g t u : K) (w : List (Letter K)) (len : w.length≤3) :
    low A b g u ⬝ᵥ run A w (high A g t)=trace g t u w := by
  rw [rear_expansion,front_expansion]
  simp only [map_sub,map_smul,smul_eq_mul]
  have paid (a l : List (Letter K)) (h : a.length=2) (h' : l.length=2) :
      reading A b l (run A w (run A a 1))=model (a++(w++l)) 1 :=
    paid_sandwich o a w l (by omega)
  rw [paid _ _ (show (frontMark g t).length=2 from rfl) (show (dualMark g u).length=2 from rfl),
    paid _ _ (show (twiceHop g).length=2 from rfl) (show (dualMark g u).length=2 from rfl),
    paid _ _ (show (frontMark g t).length=2 from rfl) (show (twiceHop g).length=2 from rfl),
    paid _ _ (show (twiceHop g).length=2 from rfl) (show (twiceHop g).length=2 from rfl)]
  rfl

end RKResearch.Certified.Graded.DepthEight.Accelerated
