module

public import RKCert.ReviewedNative.SDIRK8OneEndedAcceleratedRead
public import RKCert.ReviewedNative.GradedSupportWordScan

@[expose] public section

/-! Actual oriented word actions and their paid pairings. The adjoint
starts from the original covector, uses the reflected clock, and is never
a componentwise substitution for a nonlinear rooted order condition. -/
namespace RKResearch.Certified.Graded.OrientedPencil
open ShiftedWords ShiftedWords.Mirror ShiftedProbes RearRead DepthEight.Accelerated
open scoped Matrix
variable {K : Type*} [Field K] {s : ℕ}

theorem reverse_twice (w : List (Letter K)) : reverse (reverse w)=w := by
  induction w with
  | nil=>rfl
  | cons a w ih=>cases a <;> simp [reverse,reverse_append,ih]

theorem sign_reversed (w : List (Letter K)) : sign (reverse w)=sign w := by
  induction w with
  | nil=>rfl
  | cons a w ih=>cases a <;> simp [reverse,sign_append,sign,ih]

theorem sign_self (w : List (Letter K)) : sign w*sign w=1 := by
  induction w with
  | nil=>simp [sign]
  | cons a w ih=>cases a <;> simp [sign,ih]

def backward (A : Matrix (Fin s) (Fin s) K) :
    List (Letter K)→(Fin s→K)→Fin s→K
  | [],r=>r
  | .hop g::w,r=>backward A w (reverseStep A g r)
  | .mark z::w,r=>backward A w (reverseMark A z r)

theorem backward_pair (A : Matrix (Fin s) (Fin s) K) (r v : Fin s→K) (w : List (Letter K)) :
    backward A w r ⬝ᵥ v=sign w*reading A r (reverse w) v := by
  induction w generalizing r v with
  | nil=>simp [backward,sign,reverse,reading]
  | cons a w ih=>
    cases a with
    | hop g=>
      rw [backward,ih,reverse,sign,read_append_run,read_run]
      change sign w*(reverseStep A g r ⬝ᵥ run A (reverse w) v)=sign w*(r ⬝ᵥ act A (.hop g) (run A (reverse w) v))
      rw [pull_hop]
    | mark e=>
      rw [backward,ih,reverse,sign,read_append_run,read_run]
      let x:=run A (reverse w) v
      change sign w*(reverseMark A e r ⬝ᵥ x)= -sign w*(r ⬝ᵥ act A (.mark (1-e)) x)
      have h:=adjAct_pair A (.mark (1-e)) r x
      rw [adj_mark_shift] at h
      change (-reverseMark A e r) ⬝ᵥ x=r ⬝ᵥ act A (.mark (1-e)) x at h
      rw [neg_dotProduct] at h
      rw [←h]
      ring

variable [CharZero K] {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}

theorem pair_front (o : HasOrder 8 A b) (g t : K) (q w : List (Letter K)) (len : q.length+w.length≤5) :
    backward A w b ⬝ᵥ run A q (high A g t)=sign w*oneRead g t (q++reverse w) := by
  rw [backward_pair,←read_append_run,front_paid o]
  simpa only [List.length_append,reverse_length] using len

theorem pair_rear (o : HasOrder 8 A b) (g t : K) (q w : List (Letter K)) (len : q.length+w.length≤5) :
    backward A q (low A b g t) ⬝ᵥ run A w 1=sign w*oneRead g t (q++reverse w) := by
  let v:=low A b g t ⬝ᵥ run A (w++reverse q) 1
  have h:=rear_paid o g t (q++reverse w) (by simpa only [List.length_append,reverse_length] using len)
  rw [reverse_append,reverse_twice,sign_append,sign_reversed] at h
  rw [backward_pair,←read_append_run,read_run,h]
  change sign q*v=sign w*(sign q*sign w*v)
  calc
    sign q*v=(sign w*sign w)*(sign q*v) := by rw [sign_self,one_mul]
    _ = _ := by ring

end RKResearch.Certified.Graded.OrientedPencil
