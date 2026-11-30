module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5HighHeadPenultimate

open Lean.Grind

inductive Expr where
  | unit
  | advance (e : Expr)
  | mul (e f : Expr)

def Expr.eval {I K : Type} [CommRing K]
    (A : (I → K) → I → K) : Expr → I → K
  | .unit => fun _ => 1
  | .advance e => A (e.eval A)
  | .mul e f => fun i => e.eval A i * f.eval A i

theorem restrictionKeepsEveryElementaryColumn {I J K : Type} [CommRing K]
    (idx : J → I) (A : (I → K) → I → K) (B : (J → K) → J → K)
    (restriction : ∀ x : I → K, B (fun j => x (idx j)) = fun j => A x (idx j))
    (e : Expr) : e.eval B = fun j => e.eval A (idx j) := by
  induction e with
  | unit => rfl
  | advance e h =>
    change B (e.eval B) = fun j => A (e.eval A) (idx j)
    rw [h]
    exact restriction _
  | mul e f he hf => simp only [Expr.eval, he, hf]

theorem zeroTerminalTap {K : Type} [Field K]
    (bs a : K) (hn : bs≠0) (h : a*bs=0) : a=0 := by
  have hunit : bs*bs⁻¹=1 := Field.mul_inv_cancel hn
  calc
    a = (a*bs)*bs⁻¹ := by grind only
    _ = 0 := by rw [h]; grind only

theorem terminalTap {K : Type} [CommRing K]
    (bs bj a y diagonal : K)
    (d2 : 2*diagonal=y) (d1 : bj*diagonal+bs*a=y*bj) :
    2*bs*a=bj*y := by
  grind only

end RKResearch.DIRK14.M5HighHeadPenultimate

#print axioms RKResearch.DIRK14.M5HighHeadPenultimate.restrictionKeepsEveryElementaryColumn
#print axioms RKResearch.DIRK14.M5HighHeadPenultimate.zeroTerminalTap
#print axioms RKResearch.DIRK14.M5HighHeadPenultimate.terminalTap
