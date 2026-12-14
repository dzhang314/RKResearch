module

public import RKCert.ReviewedNative.PackedScaledResidueChain
public import RKCert.ReviewedNative.PackedExprObservation
import Mathlib.Tactic.Ring

@[expose] public section

/-! A scaled Horner block uses one exact packed observation, irrespective
of the number of taps. The coefficient input order is always increasing
degree; the integer checker does not normalize a selector quotient. -/
namespace RKResearch.Certified.IntegerPolyRootReplay.ScaledHornerObservation

open ScaledResidueChain (Value)

abbrev Tap := Value × Int

def expr (t : ZP) : List Tap → Packing.Expr
  | [] => .atom []
  | (c,a)::cs => .plus (.coeff a (.atom c.residue)) (.times (.atom t) (expr t cs))

def read {K : Type*} [CommRing K] (t x : K) : List Tap → K
  | [] => 0
  | (c,_)::cs => c.read x + t*read t x cs

def scalesOK (s g : Int) (j : Nat) : List Tap → Prop
  | [] => True
  | (c,a)::cs => c.content*s^j = g*a ∧ scalesOK s g (j+1) cs

def scalesDecide (s g : Int) (j : Nat) : (cs : List Tap) → Decidable (scalesOK s g j cs)
  | [] => isTrue trivial
  | (c,a)::cs =>
    letI : Decidable (scalesOK s g (j+1) cs) := scalesDecide s g (j+1) cs
    inferInstanceAs (Decidable (c.content*s^j = g*a ∧ scalesOK s g (j+1) cs))

private theorem read_scales {K : Type*} [CommRing K] (t : Value) (g : Int) (x : K)
    (cs : List Tap) (j : Nat) (ok : scalesOK t.content g j cs) :
    (t.content : K)^j * read (t.read x) x cs =
      (g : K)*Packing.read x (expr t.residue cs) := by
  induction cs generalizing j with
  | nil => simp only [read, expr, Packing.read, eval, mul_zero]
  | cons v cs ih =>
    rcases v with ⟨c,a⟩
    change c.content*t.content^j = g*a ∧ scalesOK t.content g (j+1) cs at ok
    have ha : (c.content : K)*(t.content : K)^j = (g : K)*(a : K) := by
      simpa only [Int.cast_mul, Int.cast_pow] using congrArg (fun n : Int => (n : K)) ok.1
    have hs := ih (j+1) ok.2
    change (t.content : K)^j*(c.read x+t.read x*read (t.read x) x cs) =
      (g : K)*((a : K)*eval c.residue x + eval t.residue x*Packing.read x (expr t.residue cs))
    calc
      _ = ((c.content : K)*(t.content : K)^j)*eval c.residue x +
          eval t.residue x*((t.content : K)^(j+1)*read (t.read x) x cs) := by
        simp only [Value.read, eval_scale, pow_succ]
        ring
      _ = _ := by rw [ha, hs]; ring

/-- Once the primitive expression is read, its common scale can be put
back even in a ring where that scale is not invertible. -/
theorem eval_of_observation {K : Type*} [CommRing K] (t out : Value) (g k : Int)
    (x : K) (cs : List Tap) (scales : scalesOK t.content g 0 cs)
    (outScale : out.content = g*k)
    (obs : Packing.read x (expr t.residue cs) = (k : K)*eval out.residue x) :
    out.read x = read (t.read x) x cs := by
  calc
    out.read x = (g : K)*((k : K)*eval out.residue x) := by
      simp only [Value.read, eval_scale, outScale, Int.cast_mul, mul_assoc]
    _ = (g : K)*Packing.read x (expr t.residue cs) :=
      congrArg (fun v : K => (g : K)*v) obs.symm
    _ = _ := by simpa only [pow_zero, one_mul] using (read_scales t g x cs 0 scales).symm

/-- Soundness of one short packed Horner block. Missing or unverified
upstream coefficient reads are not provided by this theorem. -/
theorem eval_packed {K : Type*} [CommRing K] {P : ZP} {x : K} (root : eval P x = 0)
    (t out : Value) (g k : Int) (cs : List Tap) (w : Nat) (q : ZP)
    (scales : scalesOK t.content g 0 cs) (outScale : out.content = g*k)
    (paid : PackedExprObservation.check w P (expr t.residue cs) q out.residue k) :
    out.read x = read (t.read x) x cs :=
  eval_of_observation t out g k x cs scales outScale (PackedExprObservation.eval_at_root root paid)

end RKResearch.Certified.IntegerPolyRootReplay.ScaledHornerObservation

