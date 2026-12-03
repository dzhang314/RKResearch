module

public import RKCert.ReviewedNative.GradedReflectedWordAppend
public import RKCert.ReviewedNative.SDIRK8AcceleratedWordActions
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.Accelerated
open ShiftedWords ShiftedWords.Mirror ShiftedProbes CubicReads
open scoped Matrix
variable {K : Type*} [Field K]

def oneRead (g t : K) (w : List (Letter K)) :=
  slope g t*model (frontMark g t++w) 1-feedCoefficient g t*model (twiceHop g++w) 1

theorem reverse_front (g t : K) : reverse (frontMark g t)=dualMark g t := by
  change [Letter.mark (1-(g+t)),Letter.hop g]=[Letter.mark (1-g-t),Letter.hop g]
  rw [sub_add_eq_sub_sub]

variable [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}

theorem front_paid (o : HasOrder 8 A b) (g t : K) (w : List (Letter K)) (len : w.length≤5) :
    reading A b w (high A g t)=oneRead g t w := by
  rw [front_expansion]
  simp only [map_sub,map_smul,smul_eq_mul]
  rw [←read_append_run,←read_append_run]
  rw [reading_one o _ (by simp only [List.length_append];change 1+(2+w.length)≤8;omega),
      reading_one o _ (by simp only [List.length_append];change 1+(2+w.length)≤8;omega)]
  rfl

/-- The signed column starts at the original b, not a row of ones.
The sign is exactly the count of reflected marks; no silent weight
enters a denominator. -/
theorem rear_paid (o : HasOrder 8 A b) (g t : K) (w : List (Letter K)) (len : w.length≤5) :
    oneRead g t w=sign w*(low A b g t ⬝ᵥ run A (reverse w) 1) := by
  have read (u : List (Letter K)) (size : u.length=2) :
      reading A b u (run A (reverse w) 1)=model (reverse w++u) 1:=by
    rw [←read_append_run,reading_one o]
    rw [List.length_append,reverse_length,size]
    omega
  rw [rear_expansion,read _ (show (dualMark g t).length=2 from rfl),
    read _ (show (twiceHop g).length=2 from rfl)]
  have a:=model_reverse (frontMark g t++w)
  have h:=model_reverse (twiceHop g++w)
  rw [sign_append,reverse_append,reverse_front,show sign (frontMark g t)= -1 from rfl] at a
  rw [sign_append,reverse_append,show reverse (twiceHop g)=twiceHop g from rfl,
    show sign (twiceHop g)=1 from rfl] at h
  rw [oneRead,a,h]
  ring

end RKResearch.Certified.Graded.DepthEight.Accelerated
