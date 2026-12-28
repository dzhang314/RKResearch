module

public import RKCert.ReviewedNative.Chronological.DiagonalCommutatorTail
import Mathlib.Tactic.NoncommRing
import Mathlib.Algebra.Ring.Opposite
import Mathlib.Algebra.Group.Idempotent

public section

namespace RKResearch.Certified

open scoped BigOperators

/-- The mixed block from a nilpotent primary component to an
invertible complementary component vanishes in the commutator tail.
This is an identity in an arbitrary ring; the primary split is
supplied by commuting projections and an inverse on the complement. -/
theorem primary_cross_right {A : Type*} [Ring A]
    (X B P R D : A) (r N : ℕ)
    (hRP : R*P=0)
    (hBP : Commute B P) (hBR : Commute B R)
    (hD : D*B*R=R) (hnil : B^N*P=0)
    (hQ : ∀ m ≥ r, (X*B-B*X-B^2)*B^m*P=0) :
    ∀ m ≥ r, R*X*B^m*P=0 := by
  let Q := X*B-B*X-B^2
  have hXB : X*B=B*X+B^2+Q := by dsimp [Q]; noncomm_ring
  have hz (m : ℕ) : R*B^m*P=0 := by
    rw [mul_assoc, (hBP.pow_left m).eq, ← mul_assoc, hRP, zero_mul]
  have hstep (m : ℕ) (hm : m ≥ r) :
      R*X*B^(m+1)*P = B*(R*X*B^m*P) := by
    have h₁ : R*B^2*B^m*P=0 := by
      rw [mul_assoc R, ← pow_add, hz (2+m)]
    have h₂ : R*Q*B^m*P=0 := by
      simp only [mul_assoc]
      have he := hQ m hm
      change Q*B^m*P=0 at he
      rw [← mul_assoc Q, he, mul_zero]
    calc
      R*X*B^(m+1)*P = R*(X*B)*B^m*P := by rw [pow_succ']; noncomm_ring
      _ = R*(B*X+B^2+Q)*B^m*P := by rw [hXB]
      _ = R*B*X*B^m*P + R*B^2*B^m*P + R*Q*B^m*P := by noncomm_ring
      _ = B*(R*X*B^m*P) := by rw [h₁,h₂,add_zero,add_zero, ← hBR.eq]; noncomm_ring
  apply eventual_zero_of_backward_step (fun m => R*X*B^m*P) r N
  · intro m hm h
    rw [hstep m hm] at h
    calc
      R*X*B^m*P = (D*B*R)*X*B^m*P := by rw [hD]
      _ = D*(B*(R*X*B^m*P)) := by noncomm_ring
      _ = 0 := by rw [h,mul_zero]
  · intro m hm
    have he : B^m*P=0 := by
      rw [show m=(m-N)+N by omega, pow_add, mul_assoc, hnil, mul_zero]
    rw [mul_assoc, he, mul_zero]

/-- The other mixed block follows from the same lemma in the opposite
ring, with the sign of the clock reversed. -/
theorem primary_cross_left {A : Type*} [Ring A]
    (X B P R D : A) (r N : ℕ)
    (hPR : P*R=0)
    (hBP : Commute B P) (hBR : Commute B R)
    (hD : R*B*D=R) (hnil : B^N*P=0)
    (hQ : ∀ m ≥ r, P*B^m*(X*B-B*X-B^2)=0) :
    ∀ m ≥ r, P*B^m*X*R=0 := by
  open MulOpposite in
  have h := primary_cross_right (-op X) (op B) (op P) (op R) (op D) r N
    (by simpa only [← op_mul, op_zero] using congrArg op hPR)
    (by exact hBP.op)
    (by exact hBR.op)
    (by simpa only [← op_mul, mul_assoc] using congrArg op hD)
    (by simpa only [← op_pow, ← op_mul, op_zero, ← (hBP.pow_left N).eq] using congrArg op hnil)
    (by
      intro m hm
      have he := congrArg op (hQ m hm)
      simp only [← op_mul, ← op_pow, ← op_neg, ← op_sub]
      have hid : B*(-X)-(-X)*B-B^2 = X*B-B*X-B^2 := by noncomm_ring
      -- In the opposite ring multiplication reverses each factor.
      simpa only [mul_assoc, hid, op_zero] using he)
  intro m hm
  have he := h m hm
  simpa [← MulOpposite.op_mul, ← MulOpposite.op_pow, ← MulOpposite.op_neg,
    mul_neg, neg_mul, mul_assoc] using he

/-- Vanishing of both mixed blocks restores the commutator of the
primary power in the ambient ring, rather than compressing the clock. -/
theorem primary_commutator_of_cross {A : Type*} [Ring A]
    (X B P R : A) (m : ℕ) (hPR : P+R=1) (hBP : Commute B P)
    (hr : R*X*B^m*P=0) (hl : P*B^m*X*R=0) :
    X*(B^m*P)-(B^m*P)*X = P*(X*B^m-B^m*X)*P := by
  calc
    X*(B^m*P)-(B^m*P)*X =
        (P+R)*X*B^m*P-P*B^m*X*(P+R) := by
          rw [hPR,one_mul,mul_one]; simp only [mul_assoc, (hBP.pow_left m).eq]
    _ = P*X*B^m*P+R*X*B^m*P-(P*B^m*X*P+P*B^m*X*R) := by noncomm_ring
    _ = P*(X*B^m-B^m*X)*P := by rw [hr,hl,add_zero,add_zero]; noncomm_ring

/-- The high-total-degree sandwich identity is a Leibniz expansion
with all residual insertions zero. It does not require nilpotence,
a field, or triangularity. -/
theorem primary_sandwich_commutator {A : Type*} [Ring A]
    (X B P : A) (r : ℕ)
    (hQ : ∀ h k : ℕ, r ≤ h+k → P*B^h*(X*B-B*X-B^2)*B^k*P=0)
    (m h k : ℕ) (hm : r+1 ≤ h+m+k) :
    P*B^h*(X*B^m-B^m*X)*B^k*P = m • (P*B^(h+m+1+k)*P) := by
  let Q := X*B-B*X-B^2
  have hXB : X*B-B*X=B^2+Q := by dsimp [Q]; noncomm_ring
  induction m generalizing h k with
  | zero => simp
  | succ m ih =>
    have hq : P*B^(h+m)*Q*B^k*P=0 := hQ (h+m) k (by omega)
    have hpow : P*B^(h+m)*B^2*B^k*P = P*B^(h+m+2+k)*P := by
      simp only [pow_add,mul_assoc]
    calc
      P*B^h*(X*B^(m+1)-B^(m+1)*X)*B^k*P =
          P*B^h*(X*B^m-B^m*X)*B^(k+1)*P +
          P*B^(h+m)*(X*B-B*X)*B^k*P := by
            rw [pow_succ B m, pow_succ' B k, pow_add B h m]
            noncomm_ring
      _ = m • (P*B^(h+m+1+(k+1))*P) +
          P*B^(h+m)*(B^2+Q)*B^k*P := by rw [ih h (k+1) (by omega),hXB]
      _ = m • (P*B^(h+m+1+(k+1))*P) +
          (P*B^(h+m)*B^2*B^k*P+P*B^(h+m)*Q*B^k*P) := by
            simp only [mul_add,add_mul]
      _ = (m+1) • (P*B^(h+(m+1)+1+k)*P) := by
            rw [hq,add_zero,hpow,show h+m+1+(k+1)=h+(m+1)+1+k by omega,
              show h+m+2+k=h+(m+1)+1+k by omega, succ_nsmul]

/-- The full ambient primary commutator tail. The three residual
vanishings and a complementary inverse suffice over an arbitrary
ring. A primary projection can be constructed separately by Fitting's
lemma or by a Bézout identity. -/
theorem primary_commutator_tail {A : Type*} [Ring A]
    (X B P R D : A) (r N : ℕ)
    (hPP : P*P=P) (hPR : P+R=1) (hBP : Commute B P)
    (hDL : D*B*R=R) (hDR : R*B*D=R) (hnil : B^N*P=0)
    (hQr : ∀ m ≥ r, (X*B-B*X-B^2)*B^m*P=0)
    (hQl : ∀ m ≥ r, P*B^m*(X*B-B*X-B^2)=0)
    (hQ : ∀ h k : ℕ, r ≤ h+k → P*B^h*(X*B-B*X-B^2)*B^k*P=0)
    (m : ℕ) (hm : r+1 ≤ m) :
    X*(B*P)^m-(B*P)^m*X = m • ((B*P)^(m+1)) := by
  have hR : R=1-P := by rw [← hPR]; noncomm_ring
  have hRP : R*P=0 := by rw [hR,sub_mul,one_mul,hPP,sub_self]
  have hPR' : P*R=0 := by rw [hR,mul_sub,mul_one,hPP,sub_self]
  have hBR : Commute B R := by
    change B*R=R*B
    rw [hR,mul_sub,sub_mul,mul_one,one_mul,hBP.eq]
  have hr := primary_cross_right X B P R D r N hRP hBP hBR hDL hnil hQr m (by omega)
  have hl := primary_cross_left X B P R D r N hPR' hBP hBR hDR hnil hQl m (by omega)
  have hP : IsIdempotentElem P := hPP
  have hpow (n : ℕ) (hn : 0<n) : (B*P)^n=B^n*P := by
    rw [hBP.mul_pow,hP.pow_eq (Nat.ne_of_gt hn)]
  have hs := primary_sandwich_commutator X B P r hQ m 0 0 (by omega)
  simp only [pow_zero, mul_one, zero_add, add_zero] at hs
  rw [hpow m (by omega),hpow (m+1) (by omega),primary_commutator_of_cross X B P R m hPR hBP hr hl,hs]
  rw [← (hBP.pow_left (m+1)).eq,mul_assoc,hPP]

/-- The zero-primary index bound once the three high-exponent
residual vanishings are known. The only scalar assumption is that
\(r+1\) is nonzero in the integral domain. -/
theorem primary_index_bound {K ι : Type*} [CommRing K] [IsDomain K]
    [Fintype ι] [DecidableEq ι]
    (x : ι → K) (B P R D : Matrix ι ι K) (r N : ℕ)
    (hPP : P*P=P) (hPR : P+R=1) (hBP : Commute B P)
    (hDL : D*B*R=R) (hDR : R*B*D=R) (hnil : B^N*P=0)
    (hr : ((r+1 : ℕ) : K) ≠ 0)
    (hQr : ∀ m ≥ r, (Matrix.diagonal x*B-B*Matrix.diagonal x-B^2)*B^m*P=0)
    (hQl : ∀ m ≥ r, P*B^m*(Matrix.diagonal x*B-B*Matrix.diagonal x-B^2)=0)
    (hQ : ∀ h k : ℕ, r ≤ h+k →
      P*B^h*(Matrix.diagonal x*B-B*Matrix.diagonal x-B^2)*B^k*P=0) :
    (B*P)^(r+2)=0 := by
  have hP : IsIdempotentElem P := hPP
  have hn : (B*P)^(N+1)=0 := by
    rw [hBP.mul_pow,hP.pow_succ_eq,pow_succ' B N,mul_assoc,hnil,mul_zero]
  apply nilpotent_commutator_tail x (B*P) (r+1) (N+1) hr hn
  intro m hm
  rw [Nat.cast_smul_eq_nsmul K]
  exact primary_commutator_tail (Matrix.diagonal x) B P R D r N
    hPP hPR hBP hDL hDR hnil hQr hQl hQ m hm

/-- A factored residual whose summands have compatible left/right
annihilation thresholds satisfies all three primary-tail conditions.
This isolates the dimension arithmetic from the choice of pivot bases. -/
theorem residual_vanishings_of_decomposition {A ι : Type*} [Ring A] [Fintype ι]
    (B P Q : A) (w l : ι → A) (a b : ι → ℕ) (r : ℕ)
    (hQ : Q=∑ i, w i*l i)
    (ha : ∀ i, a i≤r) (hb : ∀ i, b i≤r)
    (hab : ∀ i, a i+b i≤r+1)
    (hL : ∀ i n, a i≤n → P*B^n*w i=0)
    (hR : ∀ i n, b i≤n → l i*B^n*P=0) :
    (∀ m ≥ r, Q*B^m*P=0) ∧
    (∀ m ≥ r, P*B^m*Q=0) ∧
    (∀ h k : ℕ, r≤h+k → P*B^h*Q*B^k*P=0) := by
  constructor
  · intro m hm
    rw [hQ,Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_eq_zero
    intro i _
    calc
      w i*l i*B^m*P = w i*(l i*B^m*P) := by noncomm_ring
      _ = 0 := by rw [hR i m ((hb i).trans hm),mul_zero]
  constructor
  · intro m hm
    rw [hQ,Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [←mul_assoc,hL i m ((ha i).trans hm),zero_mul]
  · intro h k hk
    rw [hQ,Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : a i≤h
    · rw [←mul_assoc (P*B^h),hL i h hi,zero_mul,zero_mul,zero_mul]
    · have hj : b i≤k := by have := hab i; omega
      calc
        P*B^h*(w i*l i)*B^k*P = P*B^h*w i*(l i*B^k*P) := by noncomm_ring
        _ = 0 := by rw [hR i k hj,mul_zero]

end RKResearch.Certified
