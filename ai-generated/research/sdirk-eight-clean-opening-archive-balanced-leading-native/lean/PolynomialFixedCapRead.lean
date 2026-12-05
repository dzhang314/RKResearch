module

public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Eval.Degree

@[expose] public section

/-! Simultaneously bound a polynomial's degree and read its
coefficient at that prescribed cap. The coefficient at the cap
is allowed to vanish, including in zero-divisor coefficient rings. -/
namespace RKResearch.Certified.PolynomialCapRead
open Polynomial

variable {R : Type*} [CommRing R]

def AtCap (p : R[X]) (d : ℕ) (a : R) : Prop :=
  p.natDegree≤d ∧ p.coeff d=a

theorem constant (a : R) : AtCap (C a) 0 a :=
  ⟨(natDegree_C a).le,coeff_C_zero⟩

theorem one : AtCap (1:R[X]) 0 1 :=
  ⟨natDegree_one.le,AddMonoidAlgebra.coeff_one_zero⟩

theorem zero (d : ℕ) : AtCap (0:R[X]) d 0 :=
  ⟨by simp,by simp⟩

theorem X_read : AtCap (X:R[X]) 1 1 :=
  ⟨natDegree_X_le,by simp⟩

theorem add {p q : R[X]} {d : ℕ} {a b : R}
    (hp : AtCap p d a) (hq : AtCap q d b) : AtCap (p+q) d (a+b) :=
  ⟨natDegree_add_le_of_degree_le hp.1 hq.1,by rw [coeff_add,hp.2,hq.2]⟩

theorem sub {p q : R[X]} {d : ℕ} {a b : R}
    (hp : AtCap p d a) (hq : AtCap q d b) : AtCap (p-q) d (a-b) :=
  ⟨by simpa only [max_self] using natDegree_sub_le_of_le hp.1 hq.1,
    by rw [coeff_sub,hp.2,hq.2]⟩

theorem neg {p : R[X]} {d : ℕ} {a : R}
    (hp : AtCap p d a) : AtCap (-p) d (-a) :=
  ⟨natDegree_neg_le_of_le hp.1,by rw [coeff_neg,hp.2]⟩

theorem mul {p q : R[X]} {d e : ℕ} {a b : R}
    (hp : AtCap p d a) (hq : AtCap q e b) : AtCap (p*q) (d+e) (a*b) :=
  ⟨natDegree_mul_le_of_le hp.1 hq.1,
    by rw [coeff_mul_add_eq_of_natDegree_le hp.1 hq.1,hp.2,hq.2]⟩

theorem const_mul {p : R[X]} {d : ℕ} {b : R} (a : R)
    (hp : AtCap p d b) : AtCap (C a*p) d (a*b) := by
  simpa only [Nat.zero_add] using mul (constant a) hp

theorem mul_const {p : R[X]} {d : ℕ} {a : R}
    (hp : AtCap p d a) (b : R) : AtCap (p*C b) d (a*b) := by
  simpa only [Nat.add_zero] using mul hp (constant b)

theorem widen {p : R[X]} {d e : ℕ} {a : R}
    (hp : AtCap p d a) (hde : d<e) : AtCap p e 0 :=
  ⟨hp.1.trans hde.le,coeff_eq_zero_of_natDegree_lt (hp.1.trans_lt hde)⟩

theorem pow {p : R[X]} {d : ℕ} {a : R}
    (hp : AtCap p d a) (n : ℕ) : AtCap (p^n) (n*d) (a^n) := by
  induction n with
  | zero=>simpa only [pow_zero,Nat.zero_mul] using (one (R:=R))
  | succ n ih=>simpa only [pow_succ,Nat.succ_mul] using mul ih hp

theorem map {S : Type*} [CommRing S] (f : R→+*S)
    {p : R[X]} {d : ℕ} {a : R} (hp : AtCap p d a) :
    AtCap (p.map f) d (f a) :=
  ⟨natDegree_map_le.trans hp.1,by rw [coeff_map,hp.2]⟩

end RKResearch.Certified.PolynomialCapRead
