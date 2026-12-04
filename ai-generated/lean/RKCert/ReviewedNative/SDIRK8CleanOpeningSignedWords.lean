module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningSignedSupport
import Mathlib.Tactic.Ring

@[expose] public section

/-! Paid scalar words for a pair of actual signed features. Clock
products are evaluated on the literal physical stage labels, without
division by any difference of labels. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open GradedPathHeight ShiftedWords ShiftedProbes
open scoped Matrix

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

def clockProduct {R : Type*} [CommRing R] : List R→R→R
  | [],_=>1
  | a::as,x=>(x-a)*clockProduct as x

theorem clockProduct_at_tag {R : Type*} [CommRing R] {x : R} {T : List R}
    (hit : x∈T) : clockProduct T x=0 := by
  induction T with
  | nil=>simp at hit
  | cons a tail ih=>
    change (x-a)*clockProduct tail x=0
    rcases List.mem_cons.mp hit with e|rest
    · rw [e,sub_self,zero_mul]
    · rw [ih rest,mul_zero]

omit [CharZero K] in
theorem clock_marks_actual (A : Matrix (Fin s) (Fin s) K) (D : List K)
    (v : Fin s→K) :
    run A (D.map Letter.mark) v=fun i=>clockProduct D (nodes A i)*v i := by
  induction D generalizing v with
  | nil=>funext i;change v i=1*v i;rw [one_mul]
  | cons a tail ih=>
    change run A (tail.map Letter.mark) (act A (.mark a) v)=_
    rw [ih,act_mark]
    funext i
    change clockProduct tail (nodes A i)*((nodes A i-a)*v i)=
      ((nodes A i-a)*clockProduct tail (nodes A i))*v i
    ring

def signedRawProfile (g t : K) (w : List (Letter K)) :=
  (-DepthEight.Accelerated.slope g t)*model (w++DepthEight.Accelerated.dualMark g t) 1-
    CubicReads.feedCoefficient g t*model (w++DepthEight.Accelerated.twiceHop g) 1

theorem signed_pair_words (F : Frame A b g) (o : HasOrder 8 A b) (ng : g≠0)
    (T : List K) :
    (T.length≤5 → g^5*(oppositeAccelerator F ⬝ᵥ (fun i=>clockProduct T (nodes A i)))=
      2*signedRawProfile g F.u (T.map Letter.mark)) ∧
    (T.length≤4 → g^6*(oppositeFollower F ⬝ᵥ (fun i=>clockProduct T (nodes A i)))=
      2*signedRawProfile g F.u (T.map Letter.mark++[.hop g])) := by
  let w:=T.map (Letter.mark : K→Letter K)
  let vec:=fun i:Fin s=>clockProduct T (nodes A i)
  have mark : run A w 1=vec:=by
    rw [clock_marks_actual A T]
    funext i
    change clockProduct T (nodes A i)*1=_
    rw [mul_one]
  have model_w (suffix : List (Letter K)) (pay : T.length+suffix.length≤5) :
      F.rearHead ⬝ᵥ run A suffix (run A w 1)=signedRawProfile g F.u (w++suffix) := by
    change DepthEight.Accelerated.low A b g F.u ⬝ᵥ run A suffix (run A w 1)=_
    rw [DepthEight.Accelerated.rear_expansion]
    have read (ends : List (Letter K)) (len : ends.length=2) :
        reading A b ends (run A suffix (run A w 1))=model (w++(suffix++ends)) 1 := by
      apply DepthEight.Accelerated.paid_sandwich o
      have hw : w.length=T.length:=by simp only [w,List.length_map]
      rw [len,hw]
      omega
    rw [read _ (show (DepthEight.Accelerated.dualMark g F.u).length=2 from rfl),
      read _ (show (DepthEight.Accelerated.twiceHop g).length=2 from rfl)]
    unfold signedRawProfile
    simp only [List.append_assoc]
  constructor
  · intro pay
    have r:=model_w [] (by simpa only [List.length_nil,Nat.add_zero] using pay)
    change F.rearHead ⬝ᵥ run A w 1=signedRawProfile g F.u (w++[]) at r
    rw [mark,List.append_nil] at r
    change g^5*(oppositeAccelerator F ⬝ᵥ vec)=_
    rw [actual_opposite_accelerator F ng,smul_dotProduct,smul_eq_mul,←mul_assoc,
      mul_comm (g^5),div_mul_cancel₀ _ (pow_ne_zero 5 ng),r]
  · intro pay
    have r:=model_w [.hop g] (by change T.length+1≤5;omega)
    change F.rearHead ⬝ᵥ act A (.hop g) (run A w 1)=_ at r
    rw [mark,DepthEight.Accelerated.pull_hop] at r
    change g^6*(oppositeFollower F ⬝ᵥ vec)=_
    rw [actual_opposite_follower F ng,smul_dotProduct,smul_eq_mul,←mul_assoc,
      mul_comm (g^6),div_mul_cancel₀ _ (pow_ne_zero 6 ng),r]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
