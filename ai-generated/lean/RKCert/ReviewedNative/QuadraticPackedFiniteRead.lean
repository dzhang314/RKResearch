module

public import RKCert.ReviewedNative.QuadraticPackedAlignedSum
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

@[expose] public section

/-! A finite packed product and sum, together with a strictly lower
Vandermonde check. The latter tests clock separation at every specialization
of the original two-coordinate algebra, including unreduced algebras. -/
namespace RKResearch.Certified.QuadraticPackedRead
open IntegerPolyRootReplay
open scoped BigOperators

def massSum : (n : ℕ)→(Fin n→Form)→Form
  | 0,_=>castP []
  | n+1,r=>together (r 0) (massSum n (fun j=>r j.succ))

def massProd (L : Law) : (n : ℕ)→(Fin n→Form)→Form
  | 0,_=>castP [1]
  | n+1,r=>prod L (r 0) (massProd L n (fun j=>r j.succ))

def powAt (L : Law) (r : Form) : ℕ→Form
  | 0=>castP [1]
  | n+1=>prod L (powAt L r n) r

variable {K : Type*} [Field K] [CharZero K]

theorem massSum_val (n : ℕ) (r : Fin n→Form) (g z : K) :
    val (massSum n r) g z=∑i,val (r i) g z := by
  induction n with
  | zero=>simp [massSum,castP_val,eval]
  | succ n ih=>rw [massSum,together_val,ih,Fin.sum_univ_succ]

theorem massProd_val (L : Law) (n : ℕ) (r : Fin n→Form) (g z : K) (law : holds L g z) :
    val (massProd L n r) g z=∏i,val (r i) g z := by
  induction n with
  | zero=>simp [massProd,castP_val,eval]
  | succ n ih=>rw [massProd,prod_val _ _ _ _ _ law,ih,Fin.prod_univ_succ]

theorem powAt_val (L : Law) (r : Form) (n : ℕ) (g z : K) (law : holds L g z) :
    val (powAt L r n) g z=(val r g z)^n := by
  induction n with
  | zero=>simp [powAt,castP_val,eval]
  | succ n ih=>rw [powAt,prod_val _ _ _ _ _ law,ih,pow_succ]

def prior {n : ℕ} (i : Fin n) (j : Fin i.val) : Fin n := ⟨j.val,lt_trans j.isLt i.isLt⟩

def gaps {n : ℕ} (L : Law) (c : Fin n→Form) (i : Fin n) :=
  massProd L i.val (fun j=>minus (c i) (c (prior i j)))

theorem separated {n : ℕ} (L : Law) (c : Fin n→Form) (g z : K) (law : holds L g z)
    (live : ∀i,val (gaps L c i) g z≠0) : Function.Injective (fun i=>val (c i) g z) := by
  have apart (i j : Fin n) (lt : i<j) : val (c i) g z≠val (c j) g z:=by
    have nz:=live j
    rw [gaps,massProd_val _ _ _ _ _ law] at nz
    have edge:=(Finset.prod_ne_zero_iff.mp nz) (⟨i.val,lt⟩ : Fin j.val) (Finset.mem_univ _)
    rw [minus_val] at edge
    exact fun eq=>edge (sub_eq_zero.mpr eq.symm)
  intro i j eq
  rcases lt_trichotomy i j with lt|same|gt
  · exact (apart i j lt eq).elim
  · exact same
  · exact (apart j i gt eq.symm).elim

end RKResearch.Certified.QuadraticPackedRead
