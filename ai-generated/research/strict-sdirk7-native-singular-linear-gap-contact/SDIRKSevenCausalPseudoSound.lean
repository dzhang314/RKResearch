module
public import SDIRKSevenCausalPseudoProgram
public import SDIRKSevenFiniteListEval
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

section
variable {A K : Type*} [Arithmetic A] [CommRing K]
local instance : Arithmetic K := ringArith K
variable (f : ProgramMap A K) (x : K)

private theorem causalScaleEval (b : A) (p : List A) :
    coeffEval f.f x (p.map (fun a=>b*a))=f.f b*coeffEval f.f x p := by
  induction p with
  | nil => simp [coeffEval]
  | cons a p ih =>
    change f.f (b*a)+x*coeffEval f.f x (p.map (fun a=>b*a))=
      f.f b*(f.f a+x*coeffEval f.f x p)
    rw [ih,ProgramMap.mul]
    ring

private theorem causalZeroPaddingEval (n : Nat) :
    coeffEval f.f x (List.replicate n (numR 0))=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change f.f (numR 0)+x*coeffEval f.f x (List.replicate n (numR 0))=0
    have z : f.f (numR 0)=0 := (f.int 0).trans Int.cast_zero
    rw [z,ih,mul_zero,add_zero]

theorem causalPseudoStep_read (a b : List A) (n m : Nat) :
    coeffEval f.f x (causalPseudoStep a b n m)=
      f.f (b[m]?.getD (numR 0))*coeffEval f.f x a-
        x^(n-m)*f.f (a[n]?.getD (numR 0))*coeffEval f.f x b := by
  unfold causalPseudoStep
  rw [ev_add,causalScaleEval,coeffEval_append_shift,causalZeroPaddingEval,zero_add,
    List.length_replicate,causalScaleEval,ProgramMap.neg]
  ring

theorem causalPseudoPath_zero (a b : List A) (path : List Nat) (m : Nat)
    (a0 : coeffEval f.f x a=0) (b0 : coeffEval f.f x b=0) :
    coeffEval f.f x (causalPseudoPath a b path m)=0 := by
  induction path generalizing a with
  | nil => exact a0
  | cons i path ih =>
    change coeffEval f.f x (causalPseudoPath (causalPseudoStep a b i m) b path m)=0
    refine ih _ ?_
    rw [causalPseudoStep_read,a0,b0,mul_zero,mul_zero,sub_self]

/-- At a physical common zero of the two input polynomials, the fixed
division-free remainder still vanishes when specialized degrees drop. -/
theorem causalFixedPseudoRemainder_zero (a b : List A) (n m : Nat)
    (a0 : coeffEval f.f x a=0) (b0 : coeffEval f.f x b=0) :
    coeffEval f.f x (causalFixedPseudoRemainder a b n m)=0 :=
  causalPseudoPath_zero f x a b _ m a0 b0

#print axioms causalPseudoStep_read
#print axioms causalFixedPseudoRemainder_zero
end
end RKResearch.Certified.MixedResidue.AAFour
end
