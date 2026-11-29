module
public import RKCert.ReviewedNative.ERK11PaidPrefixProfiles
public import RKCert.ReviewedNative.TerminalCapacity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Characteristic-zero weighted orders on native rooted profiles -/
namespace RKResearch.Certified.Graded.WeightedNative
open RKResearch FiniteRootedTree Reverse ERK11PaidPrefix
open scoped Matrix FiniteRootedTree
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

abbrev betaValue (K : Type*) [Field K] (m n : ℕ) : K :=
    (((n-1).factorial:ℕ):K) / (((m+n).factorial:ℕ):K)

def HasBetaOrder {ι : Type*} [Fintype ι] (m r : ℕ) (A : Matrix ι ι K) (b : ι→K) : Prop :=
    ∀ t : FiniteRootedTree,(t.order:ℕ)≤r → row b (normTree A t)=betaValue K m t.order

private theorem betaValue_succ (m n : ℕ) (nt : n≠0) :
    betaValue K m (n+1)=(n:K)*betaValue K (m+1) n := by
  change (n.factorial:K)/(((m+(n+1)).factorial:ℕ):K)=_
  unfold betaValue
  rw [show m+(n+1)=m+1+n by omega,←Nat.mul_factorial_pred nt,Nat.cast_mul,mul_div_assoc]

private theorem betaValue_upWeight (m n : ℕ) :
    betaValue K m n=(((m+n+1:ℕ):K))*betaValue K (m+1) n := by
  let d := (((m+n).factorial:ℕ):K)
  have dn : d≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have nz : (((m+n+1:ℕ):K))≠0 := Nat.cast_ne_zero.mpr (by omega)
  change (((n-1).factorial:ℕ):K)/d=_
  unfold betaValue
  rw [show m+1+n=m+n+1 by omega,Nat.factorial_succ,Nat.cast_mul]
  change _=(((m+n+1:ℕ):K))*((((n-1).factorial:ℕ):K)/((((m+n+1:ℕ):K))*d))
  field_simp

lemma betaValue_difference (m n : ℕ) (nt : n≠0) :
    betaValue K m n-betaValue K m (n+1)=((m+1:ℕ):K)*betaValue K (m+1) n := by
  rw [betaValue_succ m n nt,betaValue_upWeight m n]
  push_cast
  ring

def betaRise (K : Type*) [Field K] (m : ℕ) : ℕ→K
  | 0 => 1
  | k+1 => betaRise K m k*((m+k+1:ℕ):K)

section Arbitrary
variable {ι : Type*} [Fintype ι] {A : Matrix ι ι K} {b : ι→K} {m r : ℕ}

lemma betaProbe_clock (ho : HasBetaOrder m r A b) (t : FiniteRootedTree) (a : ℕ)
    (pay : (t.order:ℕ)+a≤r) : probe A b a (normTree A t)=betaValue K m ((t.order:ℕ)+a) := by
  induction a generalizing t with
  | zero => simpa only [probe,pow_zero,mul_one,Nat.add_zero] using ho t (by omega)
  | succ a ih =>
    let u := (t ◂ .leaf)
    have e : (u.order:ℕ)=(t.order:ℕ)+1 := by
      simp only [u,order,PNat.add_coe,PNat.one_coe]
    have ee : probe A b (a+1) (normTree A t)=probe A b a (normTree A u) := by
      rw [show u=(t ◂ .leaf) from rfl,normTree_clock]
      simp only [probe,row_apply,dotProduct,diag_apply,pow_succ]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [ee,ih u (by omega),e,show (t.order:ℕ)+1+a=(t.order:ℕ)+(a+1) by omega]

lemma betaProbe_reflect (ho : HasBetaOrder m r A b) (t : FiniteRootedTree) (a k : ℕ)
    (pay : (t.order:ℕ)+a+k≤r) :
    reflectedProbe A b a k (normTree A t)=betaRise K m k*betaValue K (m+k) ((t.order:ℕ)+a) := by
  induction k generalizing a with
  | zero => simpa only [reflectedProbe_zero_right,betaRise,one_mul,Nat.add_zero] using
      betaProbe_clock ho t a (by omega)
  | succ k ih =>
    rw [reflectedProbe_succ_right,ih a (by omega),ih (a+1) (by omega),←mul_sub,
      show (t.order:ℕ)+(a+1)=(t.order:ℕ)+a+1 by omega,
      betaValue_difference _ _ (by have := t.order.ne_zero; omega),betaRise]
    rw [←mul_assoc]
    rfl

/-- Actual weighted reverse seed, with `m=0` giving the repository's
ordinary reflected stage row. -/
def betaSeed (A : Matrix ι ι K) (b : ι→K) (m k : ℕ) : ι→K :=
    ((m+k+1:ℕ):K)•mat A.transpose (reflectedStageWeight A b k)-reflectedStageWeight A b (k+1)

lemma betaSeed_pair (v : ι→K) (k : ℕ) : row (betaSeed A b m k) v =
    ((m+k+1:ℕ):K)*reflectedProbe A b 0 k (mat A v)-reflectedProbe A b 0 (k+1) v := by
  simp only [row_apply,betaSeed,sub_dotProduct,smul_dotProduct,smul_eq_mul,
    mat_apply,Matrix.mulVec_transpose,Matrix.dotProduct_mulVec,reflectedProbe,pow_zero,mul_one]

lemma betaSeed_annih (ho : HasBetaOrder m r A b) (j k : ℕ) (pay : j+k+2≤r) :
    betaSeed A b m k∈annih (treeSpace A j) := by
  apply mem_annih.mpr
  change treeSpace A j ≤ (row (betaSeed A b m k)).ker
  apply Submodule.span_le.mpr
  rintro _ ⟨t,ht,rfl⟩
  change row (betaSeed A b m k) (Φ t A)=0
  have nt : (t.order:ℕ)≠0 := t.order.ne_zero
  have Aread : reflectedProbe A b 0 k (mat A (normTree A t))=
      betaRise K m k*betaValue K (m+k+1) t.order := by
    let u := (.leaf ◂ t)
    have eo : (u.order:ℕ)=(t.order:ℕ)+1 := by
      simp only [u,order,PNat.add_coe,PNat.one_coe]
      omega
    have e := betaProbe_reflect ho u 0 k (by omega)
    rw [show u=(.leaf ◂ t) from rfl,normTree_unary,map_smul,smul_eq_mul,show ((.leaf ◂ t).order:ℕ)=
      (t.order:ℕ)+1 from eo,Nat.add_zero,betaValue_succ _ _ nt] at e
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr nt) (by simpa only [mul_left_comm] using e)
  have z : row (betaSeed A b m k) (normTree A t)=0 := by
    rw [betaSeed_pair,Aread,betaProbe_reflect ho t 0 (k+1) (by omega),Nat.add_zero,betaRise]
    ring
  rw [normTree,map_smul,smul_eq_mul] at z
  exact (mul_eq_zero.mp z).resolve_left (Nat.cast_ne_zero.mpr (t.forestFactorial.ne_zero))

end Arbitrary

section Finite
variable {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {m r p : ℕ}

/-- An arbitrary weighted row can be cut at literal zero suffix slots
without changing its exact normalized rooted reads. -/
theorem prefix_hasBeta_of_suffix_zero (ha : ∀ i j,i≤j→A i j=0)
    (ho : HasBetaOrder m r A b) {n : ℕ} (hn : n≤s) (zero : ∀ i,n ≤ i.val → b i=0) :
    HasBetaOrder m r (prefixMatrix A hn) (b∘Fin.castLE hn) := by
  intro t ht
  have W : row (b∘Fin.castLE hn) (normTree (prefixMatrix A hn) t)=row b (normTree A t) := by
    rw [normTree_prefix ha hn,row_apply,dotProduct,row_apply,dotProduct]
    exact sum_prefix_zero_tail hn (fun i=>b i*normTree A t i) (fun i hi=>by rw [zero i hi,zero_mul])
  rw [W]
  exact ho t ht

lemma row_tap_eq (A : Matrix (Fin s) (Fin s) K) (b : Fin s→K) (m : ℕ) (v : Fin s→K) :
    row ((mat A.transpose^m) b) v=tap A b m v := by
  induction m generalizing v with
  | zero => simp only [pow_zero]; rfl
  | succ m ih =>
    rw [pow_succ']
    change row (mat A.transpose ((mat A.transpose^m) b)) v=tap A b (m+1) v
    rw [row_mat_transpose,ih,tap_succ]

theorem betaOrder_of_tap (ho : HasOrder p A b) (fee : m+r≤p) :
    HasBetaOrder m r A ((mat A.transpose^m) b) := by
  intro t ht
  rw [row_tap_eq,tap_normTree ho m t (by omega)]

end Finite
end
end RKResearch.Certified.Graded.WeightedNative
