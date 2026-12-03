module

public import RKCert.ReviewedNative.GradedPolynomialFiveSlots
import Mathlib.Tactic.Ring

@[expose] public section
/-! Five individual sites with labels allowed to coincide.  The three
fixed labels and the two designated donors retain their identities;
no interpolation inverse at a donor is used. -/
namespace RKResearch.Certified.FiveCardinal
open MomentWindow
variable {K : Type*} [CommRing K]

inductive Site where | zero | first | second

def atFixed : Site→Slot
  | .zero=>.origin | .first=>.first | .second=>.second
def label (X Z : K) : Site→K
  | .zero=>0 | .first=>X | .second=>Z
def sites (X Z t v : K) : Slot→K:=atSlot 0 t v X Z

def total (f : Slot→K) := f .origin+f .first+f .second+f .left+f .right
def sample (m c : Slot→K) (k : ℕ) := total (fun i=>m i*c i^k)

def marks (w : ℕ→K) (k : ℕ) : List K→K
  | []=>w k
  | a::p=>marks w (k+1) p-a*marks w k p

def hull (s : K) : List K→K
  | []=>1
  | a::p=>(s-a)*hull s p

def outside (X Z : K) : Site→List K
  | .zero=>[X,Z] | .first=>[0,Z] | .second=>[0,X]
def Fi (X Z : K) (i : Site) (s : K) := hull s (outside X Z i)
def F (X Z s : K) := s*(s-X)*(s-Z)
def fixedRead (w : ℕ→K) (X Z t v : K) (i : Site) := marks w 0 (t::v::outside X Z i)
def donorRead (w : ℕ→K) (X Z v : K) := marks w 0 [0,X,Z,v]

theorem marks_sample (m c : Slot→K) (k : ℕ) (a : List K) :
    marks (sample m c) k a=total (fun i=>m i*c i^k*hull (c i) a) := by
  induction a generalizing k with
  | nil=>simp only [marks,sample,hull,mul_one]
  | cons t p ih=>
    simp only [marks,ih,hull,total,pow_succ]
    ring

/-- Only the leading (fourth-moment) difference survives. -/
theorem quartic_gap (w v : ℕ→K) (a b c d : K) (h : ∀ k,k<4→w k=v k) :
    marks w 0 [a,b,c,d]=marks v 0 [a,b,c,d]+(w 4-v 4) := by
  simp only [marks,Nat.reduceAdd,h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide)]
  ring

theorem fixed_true (m : Slot→K) (X Z t v : K) (i : Site) :
    fixedRead (sample m (sites X Z t v)) X Z t v i=
      m (atFixed i)*(label X Z i-t)*(label X Z i-v)*Fi X Z i (label X Z i) := by
  rw [fixedRead,marks_sample]
  cases i <;> simp only [sites,atSlot,atFixed,label,outside,Fi,hull,total,pow_zero,mul_one,sub_self,
    zero_mul,mul_zero,zero_add,add_zero,sub_zero,mul_assoc]

/-- No distinctness between an individual donor and a fixed site is
needed: both sides can be zero on such a collision. -/
theorem donor_true (m : Slot→K) (X Z t v : K) :
    donorRead (sample m (sites X Z t v)) X Z v=m .left*F X Z t*(t-v) := by
  rw [donorRead,marks_sample]
  simp only [sites,atSlot,F,hull,total,pow_zero,mul_one,sub_self,zero_mul,mul_zero,zero_add,add_zero,sub_zero,mul_assoc]

theorem fixed_gap (w z : ℕ→K) (X Z t v : K) (i : Site) (h : ∀ k,k<4→w k=z k) :
    fixedRead w X Z t v i=fixedRead z X Z t v i+(w 4-z 4) := by
  cases i <;> exact quartic_gap _ _ _ _ _ _ h

theorem donor_gap (w z : ℕ→K) (X Z v : K) (h : ∀ k,k<4→w k=z k) :
    donorRead w X Z v=donorRead z X Z v+(w 4-z 4) :=
  quartic_gap _ _ _ _ _ _ h

theorem fixed_agree (w z : ℕ→K) (X Z t v : K) (i : Site) (h : ∀ k,k≤4→w k=z k) :
    fixedRead w X Z t v i=fixedRead z X Z t v i := by
  rw [fixed_gap w z _ _ _ _ i (fun k hk=>h k (by omega)),h 4 (by decide),sub_self,add_zero]

theorem donor_agree (w z : ℕ→K) (X Z v : K) (h : ∀ k,k≤4→w k=z k) :
    donorRead w X Z v=donorRead z X Z v := by
  rw [donor_gap w z _ _ _ (fun k hk=>h k (by omega)),h 4 (by decide),sub_self,add_zero]

end RKResearch.Certified.FiveCardinal
