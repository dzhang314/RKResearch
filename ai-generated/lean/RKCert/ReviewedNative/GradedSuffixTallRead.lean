module

public import RKCert.ReviewedNative.SDIRK8OneEndedAcceleratedRead
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.LostHead
open ShiftedWords ShiftedWords.Mirror CubicReads Accelerated
variable {K : Type*} [Field K]

/-- Moment of the true accelerated prefix against the jth reflected
monomial. Only scalar word identities are used in this definition. -/
def seed (g t : K) (w : List (Letter K)) (j : ℕ) :=
  slope g t*paired (frontMark g t++w) 0 j-feedCoefficient g t*paired (twiceHop g++w) 0 j

def bump : Letter K → (ℕ→K) → ℕ → K
  | .hop g,v,j => v (j+1)/((j+1:ℕ):K)-g*v j
  | .mark c,v,j => (1-c)*v j-v (j+1)

def scan : List (Letter K) → (ℕ→K) → ℕ → K
  | [],v => v
  | h::w,v => scan w (bump h v)

variable [CharZero K]

theorem seed_snoc (g t : K) (w : List (Letter K)) (h : Letter K) :
    seed g t (w++[h])=bump h (seed g t w) := by
  funext j
  cases h with
  | hop a=>simp only [seed,←List.append_assoc,append_hop,bump];ring
  | mark c=>simp only [seed,←List.append_assoc,append_mark,bump];ring

theorem seed_scan (g t : K) (a w : List (Letter K)) :
    seed g t (a++w)=scan w (seed g t a) := by
  induction w generalizing a with
  | nil=>simp only [List.append_nil,scan]
  | cons h w ih=>
    rw [show a++h::w=(a++[h])++w by simp,ih,seed_snoc]
    rfl

theorem read_scan (g t : K) (w : List (Letter K)) :
    oneRead g t w=scan w (seed g t []) 0 := by
  have en:=congrFun (seed_scan g t [] w) 0
  simpa only [List.nil_append,seed,paired_model,oneRead] using en

end RKResearch.Certified.Graded.DepthEight.LostHead
