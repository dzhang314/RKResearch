module
public import RKCert.ReviewedNative.ChronologicalSampling
public import RKCert.ReviewedNative.DyadicBudget

@[expose] public section
namespace RKResearch.Certified.DyadicSampling
open RKResearch FiniteRootedTree FilteredShift ChronologicalSampling DyadicBudget
open scoped Matrix FiniteRootedTree BigOperators Classical
noncomputable section

variable {K B P : Type*} [CommRing K] [CommRing B] [Algebra K B]
    [CommRing P] [Algebra K P]

def restrictSample (C : ℕ) {m n : ℕ} (h : m≤n) :
    (Fin (C*(n+1))→K)→ₗ[K] (Fin (C*(m+1))→K) where
  toFun v i := v (Fin.castLE (Nat.mul_le_mul_left C (Nat.succ_le_succ h)) i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Linear degree budget translated to a polynomial degree. -/
def degree (k n : ℕ) : ℕ := budget k n-1

theorem one_le_degree (k n : ℕ) : 1≤degree k n := by
  have h:=two_le_budget k n
  unfold degree
  omega

theorem degree_succ (k n : ℕ) : degree k n+1=budget k n := by
  have h:=two_le_budget k n
  unfold degree
  omega

theorem upper_degree_le (k j n : ℕ) (hj : j≤k) (hn : n≠0)
    (hd : 2^j∣n) : 2^(j+1)-1≤degree k n :=
  Nat.sub_le_sub_right (pow_le_budget k j n hj hn hd) 1

theorem lower_degree_le (j : ℕ) : 2^(j+1)-1≤2^(j+2)-1 :=
  Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (by omega)) 1

/-- Successive differences at dyadic degrees telescope. -/
theorem telescope {M : Type*} [AddCommGroup M] (T : ℕ→M) (k : ℕ) :
    T 1+∑ j : Fin k,(T (2^(j.val+2)-1)-T (2^(j.val+1)-1)) =
      T (2^(k+1)-1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [←add_assoc,ih]
    abel

theorem batch_card_sum (C k : ℕ) :
    (∑ i : Fin (2^k),Fintype.card (Fin (C*(degree k i.val+1)))) =
    C*(2^k*k+2) := by
  simp only [Fintype.card_fin,degree_succ]
  rw [←Finset.mul_sum,Fin.sum_univ_eq_sum_range (budget k),budget_sum]

/-- Nested linear-size samplers give an explicit prefix simulator
with C (k+1) 2^(k+1)+2C stages at order 2^(k+1).
Every shorter prefix and every linear output uses this same matrix. -/
theorem exists_erk_dyadic
    (C k : ℕ) (e : P→ₐ[K] B) (L : B→ₗ[K] P) (D : B→ₗ[K] B)
    (S : ∀ m : ℕ,P→ₐ[K] (Fin (C*(m+1))→K))
    (E : ∀ m : ℕ,(Fin (C*(m+1))→K)→ₗ[K] B)
    (nested : ∀ m n (h : m≤n) v,restrictSample C h (S n v)=S m v)
    (hD : ∀ v,e (L v)=D v)
    (V : ℕ→Submodule K P) (mono : Monotone V) (hone : (1:P)∈V 0)
    (hmul : ∀ i j a b,a∈V i→b∈V j→a*b∈V (i+j))
    (hL : ∀ v,L v∈V 1)
    (hE : ∀ m v,v∈V m→E m (S m v)=e v) :
    ∃ A : Matrix (Fin (C*(2^(k+1)*(k+1)+2))) (Fin (C*(2^(k+1)*(k+1)+2))) K,
      (∀ i j,i≤j→A i j=0) ∧
      (∀ p≤2^(k+1),∀ out : B→ₗ[K] K,∃ b,∀ t : FiniteRootedTree,t.order.val≤p→
        b ⬝ᵥΦ t A=out (algebraWeight D t)) := by
  let N := 2^(k+1)
  let J (i : Fin N) := Fin (C*(degree (k+1) i.val+1))
  let S' (i : Fin N) : P→ₐ[K] (J i→K) := S (degree (k+1) i.val)
  let d (j : Fin k) := 2^(j.val+1)-1
  let u (j : Fin k) := 2^(j.val+2)-1
  let T (m : ℕ) := (E m).comp (S m).toLinearMap
  let F (i : Fin N) : (J i→K)→ₗ[K] B :=
    (E 1).comp (restrictSample C (one_le_degree (k+1) i.val))
  let G (i : Fin N) (j : Fin k) : (J i→K)→ₗ[K] B :=
    if h : u j≤degree (k+1) i.val then
      (E (u j)).comp (restrictSample C h) -
        (E (d j)).comp (restrictSample C ((lower_degree_le j.val).trans h))
    else 0
  have hT : ∀ (j : Fin k) v,v∈V (d j)→(T (u j)-T (d j)) v=0 := by
    intro j v hv
    change E (u j) (S (u j) v)-E (d j) (S (d j) v)=0
    rw [hE _ _ (mono (lower_degree_le j.val) hv),hE _ _ hv,sub_self]
  have hF : ∀ i v,F i (S' i v)=T 1 v := by
    intro i v
    change E 1 (restrictSample C _ (S _ v))=E 1 (S 1 v)
    rw [nested]
  have hG : ∀ (i : Fin N) (j : Fin k),d j+1 ≤ i.val → (d j+1)∣i.val →
      ∀ v,G i j (S' i v)=(T (u j)-T (d j)) v := by
    intro i j hi hd v
    have hdj : d j+1=2^(j.val+1) := by
      change 2^(j.val+1)-1+1=2^(j.val+1)
      have hh : 0<2^(j.val+1) := by positivity
      omega
    rw [hdj] at hi hd
    have h : u j≤degree (k+1) i.val := upper_degree_le (k+1) (j.val+1) i.val
      (by have := j.isLt; omega) (by
        have hh : 0<2^(j.val+1) := by positivity
        omega) hd
    simp only [G,dif_pos h,LinearMap.sub_apply,LinearMap.comp_apply]
    change E (u j) (restrictSample C _ (S _ v))-
      E (d j) (restrictSample C _ (S _ v))=E (u j) (S (u j) v)-E (d j) (S (d j) v)
    rw [nested,nested]
  have hfull : ∀ v∈V (N-1), T 1 v+∑ j : Fin k,(T (u j) v-T (d j) v)=e v := by
    intro v hv
    change T 1 v+∑ j : Fin k,(T (u j) v-T (d j) v)=e v
    rw [telescope (fun m=>T m v) k]
    exact hE _ _ hv
  have h := exists_erk_from_periodic_bands (J:=J) e L D d S' F G (T 1)
    (fun j=>T (u j)-T (d j)) hD V mono hone hmul hL hT hF hG hfull
  have hc : (∑ i : Fin N,Fintype.card (J i))=C*(2^(k+1)*(k+1)+2) :=
    batch_card_sum C (k+1)
  rw [hc] at h
  exact h

/-- Prescribing a common diagonal does not change the dyadic bound.
The polynomial lift is chosen for the shifted reference extension. -/
theorem exists_sdirk_dyadic
    (C k : ℕ) (e : P→ₐ[K] B) (L : B→ₗ[K] P) (D : B→ₗ[K] B) (a : K)
    (S : ∀ m : ℕ,P→ₐ[K] (Fin (C*(m+1))→K))
    (E : ∀ m : ℕ,(Fin (C*(m+1))→K)→ₗ[K] B)
    (nested : ∀ m n (h : m≤n) v,restrictSample C h (S n v)=S m v)
    (hD : ∀ v,e (L v)=((D-a • LinearMap.id : B→ₗ[K] B) v))
    (V : ℕ→Submodule K P) (mono : Monotone V) (hone : (1:P)∈V 0)
    (hmul : ∀ i j a b,a∈V i→b∈V j→a*b∈V (i+j))
    (hL : ∀ v,L v∈V 1)
    (hE : ∀ m v,v∈V m→E m (S m v)=e v) :
    ∃ A : Matrix (Fin (C*(2^(k+1)*(k+1)+2))) (Fin (C*(2^(k+1)*(k+1)+2))) K,
      (∀ i j,i<j→A i j=0) ∧ (∀ i,A i i=a) ∧
      (∀ p≤2^(k+1),∀ out : B→ₗ[K] K,∃ b,∀ t : FiniteRootedTree,t.order.val≤p→
        b ⬝ᵥΦ t A=out (algebraWeight D t)) := by
  obtain ⟨A,hA,hout⟩ := exists_erk_dyadic C k e L (D-a • LinearMap.id) S E nested hD
    V mono hone hmul hL hE
  refine ⟨A+a • 1,?_,?_,?_⟩
  · intro i j hij
    simp [hA i j hij.le,Matrix.one_apply_ne hij.ne]
  · intro i
    simp [hA i i le_rfl]
  · intro p hp out
    obtain ⟨b,hb⟩:=hout p hp out
    refine ⟨b,fun t ht=>?_⟩
    have hs:=algebra_tableau_prefix_shift (D-a • LinearMap.id) out A b p a hb t ht
    simpa [sub_add_cancel] using hs

end
end RKResearch.Certified.DyadicSampling
