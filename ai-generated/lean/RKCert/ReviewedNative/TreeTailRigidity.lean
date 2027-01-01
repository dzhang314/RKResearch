module
public import RKResearch.OrderConditions
public import RKCert.ReviewedNative.ExtrapolationPrincipalMoment

@[expose] public section
namespace RKResearch.Certified.TreeTailRigidity
open Polynomial FiniteRootedTree
open scoped Matrix Polynomial BigOperators
variable {R : Type*} [CommRing R] [IsDomain R]

/-- A block of as many consecutive vanishing moments as nonzero samples
can be shifted one place backwards. Repeated samples cause no problem. -/
theorem moment_back (m n : ℕ) (x w : Fin m → R) (hx : ∀ i,x i ≠ 0)
    (h : ∀ k, 1 ≤ k → k ≤ m → ∑ i,w i*x i^(n+k)=0) :
    ∑ i,w i*x i^n=0 := by
  classical
  let f : R[X] := ∏ i, (X-C (x i))
  have hh := ExtrapolationPrincipalMoment.moment_recurrence m n x w
  change (∑ k ∈ Finset.range (m+1), f.coeff k*(∑ i,w i*x i^(n+k)))=0 at hh
  have he : (∑ k ∈ Finset.range (m+1), f.coeff k*(∑ i,w i*x i^(n+k))) =
      f.coeff 0*(∑ i,w i*x i^n) := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k hk hk0
      rw [h k (Nat.pos_of_ne_zero hk0) (by simpa using Finset.mem_range.mp hk)]
      simp
    · simp
  rw [he] at hh
  have hc : f.coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero]
    simp only [f,eval_prod,eval_sub,eval_X,eval_C,zero_sub]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => neg_ne_zero.mpr (hx i))
  exact (mul_eq_zero.mp hh).resolve_left hc

theorem moment_block (m n : ℕ) (x w : Fin m→R) (hx : ∀ i,x i≠0)
    (hm : 0 < m) (h : ∀ k<m, ∑ i,w i*x i^(n+k)=0) :
    ∑ i,w i*x i^0=0 := by
  induction n with
  | zero => simpa using h 0 hm
  | succ n ih =>
    apply ih
    intro k hk
    by_cases hk0 : k=0
    · subst k
      simp only [Nat.add_zero]
      apply moment_back m n x w hx
      intro j hj hjm
      have he := h (j-1) (by omega)
      rwa [show n+j = n.succ+(j-1) by omega]
    · have he := h (k-1) (by omega)
      rwa [show n+k = n.succ+(k-1) by omega]

/-- Positive moments ignore zero samples. A block of m consecutive
positive moments determines whether the first moment vanishes. -/
theorem positive_moment_block (m n : ℕ) (x w : Fin m→R)
    (h : ∀ k<m, ∑ i,w i*x i^(n+1+k)=0) :
    ∑ i,w i*x i=0 := by
  classical
  by_cases hm : 0<m
  · let y : Fin m→R := fun i=>if x i=0 then 1 else x i
    have hy : ∀ i,y i≠0 := by
      intro i
      simp only [y]
      split <;> simp_all
    have he (k : ℕ) : (∑ i,(w i*x i)*y i^k) = ∑ i,w i*x i^(k+1) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : x i=0
      · simp [hi,y]
      · simp [y,hi,pow_succ,mul_assoc,mul_left_comm,mul_comm]
    have hh := moment_block m n y (fun i=>w i*x i) hy hm (fun k hk=>by
      rw [he]
      rw [show n+k+1 = n+1+k by omega]
      exact h k hk)
    simpa using hh
  · have he : m=0 := by omega
    subst m
    simp

/-- Repeated rooted sum; the zero power is the leaf. -/
def rootedPower (t : FiniteRootedTree) : ℕ → FiniteRootedTree
  | 0 => leaf
  | k+1 => rootedSum (rootedPower t k) t

omit [IsDomain R] in
theorem weight_power (t : FiniteRootedTree) (A : Matrix (Fin m) (Fin m) R) (k : ℕ) :
    Φ (rootedPower t k) A = (Φ t A)^k := by
  induction k with
  | zero => simp [rootedPower,Φ]
  | succ k ih => simp only [rootedPower,Φ_rootedSum,ih,pow_succ]

theorem order_power (t : FiniteRootedTree) (k : ℕ) :
    ((rootedPower t k).order : ℕ) = 1+k*((t.order : ℕ)-1) := by
  induction k with
  | zero => simp [rootedPower,order]
  | succ k ih =>
    have ht : 0 < (t.order : ℕ) := t.order.pos
    have hpos : 1 < (rootedPower t k).order + t.order := by
      have hh : 0 < ((rootedPower t k).order : ℕ) := (rootedPower t k).order.pos
      change 1 < ((rootedPower t k).order : ℕ) + (t.order : ℕ)
      omega
    simp only [rootedPower,order_rootedSum,PNat.sub_coe,hpos,ite_true,PNat.add_coe,PNat.one_coe,ih,Nat.succ_mul]
    omega

theorem nonleaf_order (t : FiniteRootedTree) (ht : t≠leaf) :
    2 ≤ (t.order : ℕ) := by
  cases t with
  | leaf => exact False.elim (ht rfl)
  | butcherProduct a b =>
    have ha := a.order.pos
    have hb := b.order.pos
    simp only [order,PNat.add_coe]
    omega

/-- If two outputs agree on a tail of the rooted series, they agree
on every nonleaf. No triangularity, order or characteristic restriction. -/
theorem tail_rigidity {m N : ℕ} (A : Matrix (Fin m) (Fin m) R) (b d : Fin m→R)
    (h : ∀ u : FiniteRootedTree, N ≤ (u.order : ℕ) → b ⬝ᵥ Φ u A=d ⬝ᵥ Φ u A)
    (t : FiniteRootedTree) (ht : t≠leaf) :
    b ⬝ᵥ Φ t A = d ⬝ᵥ Φ t A := by
  have hm : ∀ k<m, ∑ i,(b i-d i)*(Φ t A i)^(N+1+k)=0 := by
    intro k hk
    have he := h (rootedPower t (N+1+k)) (by
      rw [order_power]
      have hp : 1 ≤ (t.order : ℕ)-1 := by have := nonleaf_order t ht; omega
      have hmul := Nat.mul_le_mul_left (N+1+k) hp
      simp only [Nat.mul_one] at hmul
      omega)
    rw [weight_power] at he
    simpa [dotProduct,sub_mul,Finset.sum_sub_distrib,sub_eq_zero] using he
  have he := positive_moment_block m N (Φ t A) (fun i=>b i-d i) hm
  simpa [dotProduct,sub_mul,Finset.sum_sub_distrib,sub_eq_zero] using he

end RKResearch.Certified.TreeTailRigidity
