module
public import RKCert.ReviewedNative.TreeTailRigidity
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
namespace RKResearch.Certified.ReducedTreeTailRigidity
open FiniteRootedTree TreeTailRigidity
open scoped Matrix
variable {R : Type*} [CommRing R] [IsReduced R]

/-- Cancellation in all prime quotients gives tail rigidity over every
reduced ring, including rings with zero divisors. -/
theorem positive_moment_block_reduced (m n : ℕ) (x w : Fin m→R)
    (h : ∀ k<m, ∑ i,w i*x i^(n+1+k)=0) :
    ∑ i,w i*x i=0 := by
  apply isNilpotent_iff_eq_zero.mp
  apply nilpotent_iff_mem_prime.mpr
  intro J hJ
  let _ : J.IsPrime := hJ
  let f := Ideal.Quotient.mk J
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have hh := positive_moment_block m n (fun i=>f (x i)) (fun i=>f (w i))
    (fun k hk=>by
      have he := congrArg f (h k hk)
      simpa [map_sum,map_mul,map_pow] using he)
  simpa [map_sum,map_mul] using hh

omit [IsReduced R] in
theorem reduced_iff_positive_moment_block :
    IsReduced R ↔ ∀ (m n : ℕ) (x w : Fin m→R),
      (∀ k<m, ∑ i,w i*x i^(n+1+k)=0) → ∑ i,w i*x i=0 := by
  constructor
  · intro hr
    let _ : IsReduced R := hr
    exact positive_moment_block_reduced
  · intro h
    apply (isReduced_iff_pow_one_lt 2 (by decide)).mpr
    intro a ha
    have he := h 1 1 (fun _=>a) (fun _=>1) (by
      intro k hk
      have hk0 : k=0 := by omega
      subst k
      simpa using ha)
    simpa using he

/-- Concatenation of two different stage lists reduces equality to the
positive moment block. -/
theorem moment_comparison {m l n : ℕ} (x b : Fin m→R) (y d : Fin l→R)
    (h : ∀ k<m+l, ∑ i,b i*x i^(n+1+k)=∑ i,d i*y i^(n+1+k)) :
    ∑ i,b i*x i=∑ i,d i*y i := by
  have hs (k : ℕ) : (∑ i, (Fin.append b (fun j=> -d j)) i *
      (Fin.append x y i)^k) =
      (∑ i,b i*x i^k)-(∑ i,d i*y i^k) := by
    rw [Fin.sum_univ_add]
    simp [Fin.append_left,Fin.append_right,neg_mul,Finset.sum_neg_distrib,sub_eq_add_neg]
  have hh := positive_moment_block_reduced (m+l) n (Fin.append x y)
    (Fin.append b (fun j=> -d j)) (fun k hk=>by rw [hs,h k hk,sub_self])
  have he := hs 1
  simp only [pow_one] at he
  rw [he] at hh
  exact sub_eq_zero.mp hh

/-- A finite block of repeated rooted sums determines one nonleaf
elementary weight even for different stage matrices. -/
theorem finite_rooted_power_test {m l n : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin l) (Fin l) R)
    (b : Fin m→R) (d : Fin l→R) (t : FiniteRootedTree)
    (h : ∀ k<m+l, b ⬝ᵥ Φ (rootedPower t (n+1+k)) A =
      d ⬝ᵥ Φ (rootedPower t (n+1+k)) B) :
    b ⬝ᵥ Φ t A=d ⬝ᵥ Φ t B := by
  apply moment_comparison (n:=n) (Φ t A) b (Φ t B) d
  intro k hk
  simpa [weight_power,dotProduct] using h k hk

/-- Agreement on the high-order tail implies agreement at every nonleaf
over any reduced commutative ring. -/
theorem tail_rigidity_reduced {m l N : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin l) (Fin l) R)
    (b : Fin m→R) (d : Fin l→R)
    (h : ∀ u : FiniteRootedTree, N ≤ (u.order : ℕ) → b ⬝ᵥ Φ u A=d ⬝ᵥ Φ u B)
    (t : FiniteRootedTree) (ht : t≠leaf) :
    b ⬝ᵥ Φ t A=d ⬝ᵥ Φ t B := by
  apply finite_rooted_power_test (n:=N) A B b d t
  intro k hk
  apply h
  rw [order_power]
  have hp : 1 ≤ (t.order : ℕ)-1 := by have := nonleaf_order t ht; omega
  have hh := Nat.mul_le_mul_left (N+1+k) hp
  simp only [Nat.mul_one] at hh
  omega

omit [IsReduced R] in
theorem one_stage_weight (a : R) (t : FiniteRootedTree) :
    Φ t (fun (_ _ : Fin 1)=>a) 0 = a^((t.order : ℕ)-1) := by
  induction t with
  | leaf => simp [Φ,order]
  | butcherProduct u v hu hv =>
    have h1 := u.order.pos
    have h2 := v.order.pos
    simp only [Φ,Pi.mul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_one,hu,hv,order,PNat.add_coe]
    rw [mul_comm a,← mul_assoc,← pow_add,← pow_succ]
    congr 1
    omega

omit [IsReduced R] in
/-- The reduced-ring assumption is also necessary, already among
one-stage tableaux. -/
theorem reduced_iff_tail_rigidity :
    IsReduced R ↔ ∀ (m l N : ℕ)
      (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin l) (Fin l) R)
      (b : Fin m→R) (d : Fin l→R),
      (∀ u : FiniteRootedTree, N ≤ (u.order : ℕ) → b ⬝ᵥ Φ u A=d ⬝ᵥ Φ u B) →
      ∀ t : FiniteRootedTree, t≠leaf → b ⬝ᵥ Φ t A=d ⬝ᵥ Φ t B := by
  constructor
  · intro hr
    let _ : IsReduced R := hr
    exact fun _ _ _ => tail_rigidity_reduced
  · intro h
    apply (isReduced_iff_pow_one_lt 2 (by decide)).mpr
    intro a ha
    let A : Matrix (Fin 1) (Fin 1) R := fun _ _=>a
    have hh : ∀ t : FiniteRootedTree, 3 ≤ (t.order : ℕ) →
        (1 : Fin 1→R) ⬝ᵥ Φ t A=(0 : Fin 1→R) ⬝ᵥ Φ t A := by
      intro t ht
      simp only [dotProduct,Fin.sum_univ_one,Pi.one_apply,one_mul,Pi.zero_apply,zero_mul,A,one_stage_weight]
      rw [show (t.order : ℕ)-1=2+((t.order : ℕ)-3) by omega,pow_add,ha,zero_mul]
    have he := h 1 1 3 A A 1 0 hh (butcherProduct leaf leaf) (by intro he; cases he)
    simpa [dotProduct,Matrix.mulVec,Fin.sum_univ_one,A,one_stage_weight,order,PNat.add_coe] using he

end RKResearch.Certified.ReducedTreeTailRigidity
