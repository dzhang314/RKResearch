module

public import RKCert.ReviewedNative.SDIRK8CutTargetFactors
public import RKCert.ReviewedNative.SDIRK8ShiftedScalarDefs

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.PackedCuts
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

theorem power_read {R : Type*} [CommRing R] (g : R) (p : Expr) (n : ℕ) :
    Packing.read g (powE p n)=(Packing.read g p)^n := by
  induction n with
  | zero => simp [powE,Packing.read,eval]
  | succ n ih =>
    change Packing.read g p*Packing.read g (powE p n)=_
    rw [ih,pow_succ,mul_comm]

def candidate {K : Type*} [CommRing K] (g : K) := ∃ p∈retained,eval p g=0

variable {K : Type*} [Field K]

theorem fg_eval (g : K) : eval fg g=g := by simp [fg,eval]
theorem fL_eval (g : K) : eval fL g= -ShiftedWords.L g := by
  simp only [fL,eval,ShiftedWords.L]
  push_cast
  ring

def listed (f : List (ZP×ℕ)) := f.all (fun t=>decide (t.1=fg ∨ t.1=fL ∨ t.1∈retained))

theorem productE_nonzero (g : K) (f : List (ZP×ℕ)) (guard : ∀ t∈f,eval t.1 g≠0) :
    Packing.read g (productE f)≠0 := by
  induction f with
  | nil => simp [productE,Packing.read,eval]
  | cons t f ih =>
    obtain ⟨p,n⟩ := t
    change Packing.read g (powE (.atom p) n)*Packing.read g (productE f)≠0
    rw [power_read]
    exact mul_ne_zero (pow_ne_zero _ (guard (p,n) (List.mem_cons_self ..)))
      (ih (fun t ht=>guard t (List.mem_cons_of_mem _ ht)))

theorem candidates_of_gate [CharZero K] (g : K) (nz : g≠0) (tall : ShiftedWords.L g≠0)
    (unit : ℤ) (u : unit≠0) (f : List (ZP×ℕ)) (ok : listed f=true)
    (h : Packing.read g (gate unit f)=0) : candidate g := by
  by_contra no
  change (unit:K)*Packing.read g (productE f)=0 at h
  have uc : (unit:K)≠0 := by exact_mod_cast u
  refine (mul_ne_zero uc (productE_nonzero g f ?_)) h
  intro t ht
  have v := of_decide_eq_true (List.all_eq_true.mp ok t ht)
  rcases v with t0|tL|tp
  · rw [t0,fg_eval];exact nz
  · rw [tL,fL_eval];exact neg_ne_zero.mpr tall
  · exact fun eq=>no ⟨t.1,tp,eq⟩

end RKResearch.Certified.Graded.IntegralWord.PackedCuts
