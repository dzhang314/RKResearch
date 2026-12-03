module

public import RKCert.ReviewedNative.GradedMissingCoordinatePivot
public import RKCert.ReviewedNative.GradedChainCausalSections
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! A delayed fourth grade-two pivot makes the fourth physical clock
a second arithmetic step. Three known strict pivots suffice; no clock
separation or nonzero weight at the second or third site is assumed. -/
namespace RKResearch.Certified.Graded.CausalFour
open RearRead Module
variable {I K : Type*} [Fintype I] [Field K]
variable {M : (I→K)→ₗ[K](I→K)} {p : Fin 10→I}

private def embed {n : ℕ} (cap : n≤10) (i : Fin n) : Fin 10:=⟨i.val,lt_of_lt_of_le i.isLt cap⟩

theorem delayed_fourth_clock (P : Window M (p 0) (p 1) (p 2) (p 3))
    (S : Submodule K (I→K)) (Q : (I→K)→(I→K)) {k : K} (nk : k≠0)
    (lift : ∀i v,Before p i v → Q v (p i)=k*v (p i)) (cap : finrank K S≤4)
    {z h w : I→K} (z0 : z (p 0)≠0) (a : P.a10≠0) (c : P.a21≠0) (d : P.a32≠0)
    (pay0 : Q z∈S) (pay1 : Q (M z)∈S) (pay2 : Q (M (M z))∈S)
    (payW : Q w∈S) (payF : discrepancy M h z∈S) (early : Before p 4 w)
    (alive : w (p 4)≠0) : h (p 3)=2*h (p 2)-h (p 1) := by
  let v : Fin 3→I→K:=![z,M z,M (M z)]
  have mem (i : Fin 3) : Q (v i)∈S:=by fin_cases i <;> first | exact pay0 | exact pay1 | exact pay2
  have tri (i : Fin 3) (j : Fin 10) (less : j.val < i.val) : v i (p j)=0:=by
    fin_cases i
    · change j.val < 0 at less
      omega
    · change j.val < 1 at less
      have e : j=0:=by omega
      rw [e]
      exact P.zero _
    · change j.val < 2 at less
      obtain e|e : j=0 ∨ j=1:=by omega
      · rw [e];exact P.zero _
      · rw [e];change M (M z) (p 1)=0;rw [P.one,P.zero,mul_zero]
  have piv (i : Fin 3) : v i (p (embed (by decide) i))≠0:=by
    fin_cases i
    · exact z0
    · change M z (p 1)≠0
      rw [P.one]
      exact mul_ne_zero a z0
    · change M (M z) (p 2)≠0
      rw [P.two,P.zero,P.one,mul_zero,zero_add]
      exact mul_ne_zero c (mul_ne_zero a z0)
  have wlive : Q w≠0:=by
    intro eq
    have zq:=congrFun eq (p 4)
    rw [lift 4 _ early] at zq
    exact mul_ne_zero nk alive zq
  let site : Fin 4→I:=fun j=>p (embed (by decide) j)
  have f:=three_discrepancy P h z
  have dead : discrepancy M h z (p 3)=0:=by
    refine missing_coordinate_pivot S site (fun i=>Q (v i)) cap mem ?_ ?_ payF ?_ payW wlive ?_
    · intro i
      change Q (v i) (p (embed (by decide) i))≠0
      rw [lift _ _ (fun j lt=>tri i j lt)]
      exact mul_ne_zero nk (piv i)
    · intro i j lt
      change Q (v j) (p (embed (by decide) i))=0
      rw [lift _ _ (fun l smaller=>tri j l (lt_trans smaller lt)),tri j _ lt,mul_zero]
    · intro j
      fin_cases j <;> first | exact f.1 | exact f.2.1 | exact f.2.2.1
    · intro j
      have before : embed (by decide) j < (4:Fin 10):=j.isLt
      change Q w (p (embed (by decide) j))=0
      rw [lift _ _ (fun l earlier=>early l (lt_trans earlier before)),early _ before,mul_zero]
  rw [f.2.2.2] at dead
  exact sub_eq_zero.mp (((mul_eq_zero.mp dead).resolve_right
    (mul_ne_zero (mul_ne_zero (mul_ne_zero d c) a) z0))) |>.symm

end RKResearch.Certified.Graded.CausalFour
