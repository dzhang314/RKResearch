module
public import RKCert.ReviewedNative.IntegerPolyRootReplay
public import RKCert.ReviewedNative.FiniteScaledOrderCheck
import all Init.Data.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.PolynomialTreeReplay
open RKResearch FiniteRootedTree IntegerPolyRootReplay
open scoped Matrix BigOperators

def sumP : (n : ℕ) → (Fin n→ZP) → ZP
  | 0,_ => []
  | n+1,f => add (f 0) (sumP n fun i=>f i.succ)

theorem eval_sumP {R : Type*} [CommRing R] (x : R) (n : ℕ) (f : Fin n→ZP) :
    eval (sumP n f) x = ∑ i,eval (f i) x := by
  induction n with
  | zero => simp [sumP,eval]
  | succ n ih => simp [sumP,eval_add,ih,Fin.sum_univ_succ]

def powP (p : ZP) : ℕ→ZP
  | 0 => [1]
  | n+1 => mul p (powP p n)

theorem eval_powP {R : Type*} [CommRing R] (x : R) (p : ZP) (n : ℕ) :
    eval (powP p n) x=eval p x^n := by
  induction n with
  | zero => simp [powP,eval]
  | succ n ih => rw [powP,eval_mul,ih,pow_succ,mul_comm]

variable {s : ℕ}
def stageP (A : Fin s→Fin s→ZP) : FiniteRootedTree→Fin s→ZP
  | .leaf,_ => [1]
  | .butcherProduct t u,i =>
    mul (stageP A t i) (sumP s fun j=>mul (A i j) (stageP A u j))

def matrixAt {R : Type*} [CommRing R] (A : Fin s→Fin s→ZP) (x : R) :
    Matrix (Fin s) (Fin s) R := fun i j=>eval (A i j) x

def vectorAt {R : Type*} [CommRing R] (b : Fin s→ZP) (x : R) :
    Fin s→R := fun i=>eval (b i) x

theorem eval_stageP {R : Type*} [CommRing R] (A : Fin s→Fin s→ZP) (x : R)
    (t : FiniteRootedTree) (i : Fin s) :
    eval (stageP A t i) x = Φ t (matrixAt A x) i := by
  induction t generalizing i with
  | leaf => simp [stageP,eval,Φ]
  | butcherProduct t u ht hu =>
    simp [stageP,eval_mul,eval_sumP,ht,hu,Φ,Matrix.mulVec,dotProduct,matrixAt]

def outP (A : Fin s→Fin s→ZP) (b : Fin s→ZP) (t : FiniteRootedTree) : ZP :=
  sumP s fun i=>mul (b i) (stageP A t i)

theorem eval_outP {R : Type*} [CommRing R] (A : Fin s→Fin s→ZP)
    (b : Fin s→ZP) (x : R) (t : FiniteRootedTree) :
    eval (outP A b t) x = vectorAt b x ⬝ᵥ Φ t (matrixAt A x) := by
  simp [outP,eval_sumP,eval_mul,eval_stageP,vectorAt,dotProduct]

/-- Check integer polynomial identities for the paid elementary weights
against arbitrary polynomial target numerators. -/
def checkP (A : Fin s→Fin s→ZP) (b : Fin s→ZP)
    (d e : ZP) (target : FiniteRootedTree→ZP) (k : Int) (p : ℕ) : Bool :=
  (List.range p).all fun n => (treesOfOrderSucc n).all fun t =>
    zeroed (sub (scale (k*(t.factorial:ℕ)) (outP A b t))
      (mul (target t) (mul e (powP d ((t.order:ℕ)-1)))))

theorem checkP_sound {R : Type*} [CommRing R] (A : Fin s→Fin s→ZP)
    (b : Fin s→ZP) (d e : ZP) (target : FiniteRootedTree→ZP)
    (k : Int) (p : ℕ) (h : checkP A b d e target k p=true) (x : R)
    (t : FiniteRootedTree) (ht : (t.order:ℕ)≤p) :
    (k:R)*((t.factorial:ℕ):R)*(vectorAt b x ⬝ᵥ Φ t (matrixAt A x)) =
      eval (target t) x * eval e x * (eval d x)^((t.order:ℕ)-1) := by
  unfold checkP at h
  have hp := t.order.pos
  have hn : (t.order:ℕ)-1<p := by omega
  have hm : t∈treesOfOrderSucc ((t.order:ℕ)-1) :=
    (mem_treesOfOrderSucc _ _).2 (by omega)
  have hh := List.all_eq_true.mp (List.all_eq_true.mp h _ (List.mem_range.mpr hn)) t hm
  have hz := eval_zeroed hh x
  simp only [eval_sub,eval_scale,eval_outP,eval_mul,eval_powP,Int.cast_mul,Int.cast_natCast] at hz
  linear_combination hz

#print axioms eval_stageP
#print axioms checkP_sound
end RKResearch.Certified.PolynomialTreeReplay
