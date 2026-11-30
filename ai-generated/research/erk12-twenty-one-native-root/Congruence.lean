module

public import HornerCore

@[expose] public section
namespace ERK12Native
open Lean.Grind
attribute [local instance] Lean.Grind.Ring.intCast

/-- Pseudo-remainder step for a possibly nonmonic integer polynomial. -/
def pstep (p f : List Int) : List Int :=
  add (smul (p.getLastD 0) f)
    (smul (-f.getLastD 0) (List.replicate (f.length-p.length) 0++p))
def pseudo (p : List Int) : Nat → List Int → List Int
  | 0, f => f
  | n+1, f => if f.length < p.length then f else pseudo p n (drop (pstep p f))
theorem pstep_eval {K : Type u} [CommRing K] (x : K) (p f : List Int) (h : ev x p=0) :
    ev x (pstep p f) = (Int.cast (p.getLastD 0) : K) * ev x f := by
  simp [pstep,ev_add,ev_scale,ev_shift,h,Semiring.mul_zero,Semiring.add_zero]
private theorem left_nonzero {K : Type u} [Field K] {a b : K} (ha : a≠0)
    (hz : a*b=0) : b=0 := by
  have hb := congrArg (fun z : K=>a⁻¹*z) hz
  rw [←Semiring.mul_assoc,Field.inv_mul_cancel ha,Semiring.one_mul,Semiring.mul_zero] at hb
  exact hb
theorem pseudo_zero {K : Type u} [Field K] (x : K) (p : List Int) (h : ev x p=0)
    (hlt : (Int.cast (p.getLastD 0):K)≠0) (n : Nat) (f : List Int)
    (h0 : ev x (pseudo p n f)=0) : ev x f=0 := by
  induction n generalizing f with
  | zero => exact h0
  | succ n ih =>
    unfold pseudo at h0
    split at h0
    · exact h0
    · have he := ih _ h0
      rw [ev_drop,pstep_eval x p f h] at he
      exact left_nonzero hlt he
theorem allZero_ev {K : Type u} [CommRing K] (x : K) (p : List Int)
    (h : p.all (fun n=>n==0)=true) : ev x p=0 := by
  induction p with
  | nil => rfl
  | cons d cs ih =>
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨rfl,ht⟩:=h
    rw [ev,Ring.intCast_zero,ih ht,Semiring.mul_zero,Semiring.add_zero]
def check (p f : List Int) : Bool :=
  (pseudo p f.length f).all (·==0)
theorem check_sound {K : Type u} [Field K] (x : K) {p f : List Int}
    (h : ev x p=0) (hlt : (Int.cast (p.getLastD 0):K)≠0) (hc : check p f=true) :
    ev x f=0 :=
  pseudo_zero x p h hlt f.length f (allZero_ev x _ hc)

end ERK12Native
#print axioms ERK12Native.check_sound
