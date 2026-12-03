module

public import RKCert.ReviewedNative.GradedRangedClockCovariance
public import RKCert.ReviewedNative.GradedShiftedSquareTrace
public import RKCert.ReviewedNative.SDIRK8OneEndedAcceleratedRead
public import RKCert.ReviewedNative.SDIRK8AcceleratedSpineEnds

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.FiveFlag
open GradedPathHeight ShiftedWords Ranged ShiftedProbes CubicReads Accelerated
open scoped Matrix
variable {K : Type*} [Field K]

def front (g t : K) (w : List (Option K)) := Accelerated.oneRead g t (w.map (markCode g))

/-- A signed head on the output side in the original chronological
clock, not an ordinary unweighted transpose. -/
def rear (g t : K) (w : List (Option K)) :=
  let z:=w.map (markCode g)
  (-slope g t)*model (z++dualMark g t) 1-feedCoefficient g t*model (z++twiceHop g) 1

theorem same_polar (r u : List (Option K)→K) (s h : ℕ) (e t : List (ℕ×K))
    (eq : ∀z,z.length=h-s → r z=u z) : polar r s h e t=polar u s h e t := by
  unfold polar
  rw [eq _ (word_length ..),eq _ (word_length ..),eq _ (word_length ..),eq _ (word_length ..)]

variable {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} [CharZero K]

theorem front_code (o : HasOrder 8 A b) (g t : K) (w : List (Option K)) (pay : w.length≤5) :
    readOn (N:=edgeMatrix A g) (nodes A) b (high A g t) w=front g t w := by
  change b ⬝ᵥ GradedPathHeight.Decorations.column (edgeMatrix A g) (nodes A) w (high A g t)=_
  rw [←physical_code]
  exact front_paid o g t _ (by simpa only [List.length_map] using pay)

theorem rear_code (o : HasOrder 8 A b) (g t : K) (w : List (Option K)) (pay : w.length≤5) :
    readOn (N:=edgeMatrix A g) (nodes A) (low A b g t) 1 w=rear g t w := by
  rw [readOn,←run_column A g]
  let l:=w.map (markCode g)
  have r (u : List (Letter K)) (cap : u.length=2) :
      reading A b u (run A l 1)=model (l++u) 1 := by
    rw [←read_append_run,reading_one o]
    simp only [List.length_append,l,List.length_map,cap]
    omega
  rw [rear_expansion]
  change (-slope g t)*reading A b (dualMark g t) (run A l 1)-
    feedCoefficient g t*reading A b (twiceHop g) (run A l 1)=_
  rw [r _ (show (dualMark g t).length=2 from rfl),r _ (show (twiceHop g).length=2 from rfl)]
  rfl

/-- Retreating the real row or advancing the real column are both
legitimate. The two statements use the same original height profile. -/
theorem both {g : K} (F : Frame A b g) (o : HasOrder 8 A b)
    (D : Profile (edgeMatrix A g) b 8) (caps : F.EndControls D) {k : ℕ} {i : Fin s}
    (one : D.Alone k i) (e t : List (ℕ×K)) (he : Honest D (nodes A) e) (ht : Honest D (nodes A) t)
    (early : ∀q∈e,q.1<k) (late : ∀q∈t,k<q.1) :
    (3≤k → polar (front g F.leftShift) 3 8 e t=0) ∧
    (k≤5 → polar (rear g F.rightShift) 0 5 e t=0) := by
  have up : k≤8:=one.2.1 ▸ D.bound i one.1
  constructor
  · intro sk
    have h:=covariance D (nodes A) one sk up caps.front D.true_row e t he ht early late
    exact (same_polar _ _ 3 8 _ _ (fun w len=>front_code o _ _ w (by omega))).symm.trans h
  · intro kh
    have h:=covariance D (nodes A) one (Nat.zero_le _) kh (D.all_col (1:Fin s→K)) caps.rear e t he ht early late
    exact (same_polar _ _ 0 5 _ _ (fun w len=>rear_code o _ _ w (by omega))).symm.trans h

end RKResearch.Certified.Graded.DepthEight.FiveFlag
