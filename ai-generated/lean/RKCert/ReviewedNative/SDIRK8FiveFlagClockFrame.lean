module

public import RKCert.ReviewedNative.SDIRK8OriginalFiveFlags
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.FiveFlag
open ShiftedWords ShiftedWords.Mirror Accelerated CubicReads
variable {K : Type*} [Field K]

def mirrorSlots : List (Option K) → List (Option K)
  | []=>[]
  | none::w=>mirrorSlots w++[none]
  | some z::w=>mirrorSlots w++[some (1-z)]

theorem code_mirror (g : K) (w : List (Option K)) :
    (mirrorSlots w).map (markCode g)=reverse (w.map (markCode g)) := by
  induction w with
  | nil=>rfl
  | cons a w ih=>cases a <;> simp only [mirrorSlots,List.map_append,List.map_cons,List.map_nil,ih,markCode,reverse]

theorem front_rear [CharZero K] (g t : K) (w : List (Option K)) :
    front g t w=sign (w.map (markCode g))*rear g t (mirrorSlots w) := by
  let l:=w.map (markCode g)
  have a:=model_reverse (frontMark g t++l)
  have h:=model_reverse (twiceHop g++l)
  rw [sign_append,reverse_append,reverse_front,show sign (frontMark g t)= -1 from rfl] at a
  rw [sign_append,reverse_append,show reverse (twiceHop g)=twiceHop g from rfl,
    show sign (twiceHop g)=1 from rfl] at h
  unfold front oneRead rear
  rw [code_mirror,a,h]
  ring

/-- The first mark is in slot zero on the long side and slot one on
the short side. The two far marks always occupy slots two and three. -/
def flagWord (long : Bool) (left c d : Option K) : List (Option K) :=
  if long then [left,none,c,d,none] else [none,left,c,d,none]

def phi (R : List (Option K)→K) (long : Bool) (a c d : K) :=
  R (flagWord long none none none)*R (flagWord long (some a) (some c) (some d))-
  R (flagWord long (some a) none none)*R (flagWord long none (some c) (some d))

/-- Both reflected far marks have positive joint parity; the single
input mark has negative parity. This uses the scalar reversal of the
original weighted read, not the order of an auxiliary tableau. -/
theorem phi_rear [CharZero K] (g t : K) (long : Bool) (a c d : K) :
    phi (front g t) long a c d=
      -(phi (fun w=>rear g t (mirrorSlots w)) long a c d) := by
  unfold phi
  rw [front_rear,front_rear,front_rear,front_rear]
  cases long <;> simp only [flagWord,Bool.false_eq_true,↓reduceIte,List.map_cons,
    List.map_nil,markCode,sign,one_mul,neg_mul] <;> ring

end RKResearch.Certified.Graded.DepthEight.FiveFlag
