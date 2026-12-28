module

public import RKCert.ReviewedNative.Chronological.TriangularPrimary

public section

namespace RKResearch.Certified

open Matrix Polynomial

/-- Polynomial evaluation commutes with rectangular intertwining maps,
including both restrictions and quotients of a square operator. -/
theorem matrix_pow_intertwine {K m n : Type*} [CommRing K]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m K) (B : Matrix n n K) (S : Matrix m n K)
    (h : A*S=S*B) (k : ℕ) : A^k*S=S*B^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',Matrix.mul_assoc,ih,←Matrix.mul_assoc,h,Matrix.mul_assoc,←pow_succ']

theorem matrix_aeval_intertwine {K m n : Type*} [CommRing K]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m K) (B : Matrix n n K) (S : Matrix m n K)
    (h : A*S=S*B) (p : K[X]) : aeval A p*S=S*aeval B p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,Matrix.add_mul,Matrix.mul_add,hp,hq]
  | monomial k a =>
    rw [aeval_monomial,aeval_monomial]
    rw [← Algebra.smul_def, ← Algebra.smul_def]
    rw [Matrix.smul_mul,Matrix.mul_smul,matrix_pow_intertwine A B S h]

/-- Iterating a right inverse on an invariant complementary
component preserves that component. -/
theorem primary_right_inverse_pow {M : Type*} [Monoid M]
    (B R D : M) (hBR : Commute B R) (hD : R*B*D=R) (k : ℕ) :
    B^k*R*D^k=R := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      B^(k+1)*R*D^(k+1) = B*(B^k*R*D^k)*D := by simp only [pow_succ' B, pow_succ D, mul_assoc]
      _ = B*R*D := by rw [ih]
      _ = R := by rw [hBR.eq,hD]

/-- Left-inverse counterpart, with no additional assumptions. -/
theorem primary_left_inverse_pow {M : Type*} [Monoid M]
    (B R D : M) (hBR : Commute B R) (hD : D*B*R=R) (k : ℕ) :
    D^k*R*B^k=R := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      D^(k+1)*R*B^(k+1) = D*(D^k*R*B^k)*B := by simp only [pow_succ' D, pow_succ B, mul_assoc]
      _ = D*R*B := by rw [ih]
      _ = R := by rw [mul_assoc, ← hBR.eq, ← mul_assoc, hD]

/-- Any rectangular intertwiner maps the zero-primary component
into the zero-primary component and the complementary component
into the complementary component, even with separately chosen
Bézout polynomials. -/
theorem matrix_primary_intertwine {K m n : Type*} [CommRing K]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m K) (B : Matrix n n K) (S : Matrix m n K)
    (P R D : Matrix m m K) (p r d : Matrix n n K)
    (h : A*S=S*B) (k l : ℕ)
    (hA : P+R=1) (hB : p+r=1)
    (hAP : Commute A P) (hAR : Commute A R)
    (hBr : Commute B r)
    (hnA : A^k*P=0) (hnB : B^l*p=0)
    (hDA : D*A*R=R) (hDB : r*B*d=r) :
    P*S=S*p := by
  have hL : P*S*r=0 := by
    calc
      P*S*r = P*S*(B^k*r*d^k) := by rw [primary_right_inverse_pow B r d hBr hDB k]
      _ = P*(S*B^k)*r*d^k := by simp only [Matrix.mul_assoc]
      _ = P*(A^k*S)*r*d^k := by rw [matrix_pow_intertwine A B S h]
      _ = (A^k*P)*S*r*d^k := by
        rw [← Matrix.mul_assoc P, ← (hAP.pow_left k).eq]
      _ = 0 := by rw [hnA,Matrix.zero_mul,Matrix.zero_mul,Matrix.zero_mul]
  have hR : R*S*p=0 := by
    calc
      R*S*p = (D^l*R*A^l)*S*p := by rw [primary_left_inverse_pow A R D hAR hDA l]
      _ = D^l*R*(A^l*S)*p := by simp only [Matrix.mul_assoc]
      _ = D^l*R*(S*B^l)*p := by rw [matrix_pow_intertwine A B S h]
      _ = D^l*(R*S)*(B^l*p) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hnB,Matrix.mul_zero]
  calc
    P*S = P*S*(p+r) := by rw [hB,Matrix.mul_one]
    _ = P*S*p := by rw [Matrix.mul_add,hL,add_zero]
    _ = (P+R)*S*p := by rw [Matrix.add_mul,Matrix.add_mul,hR,add_zero]
    _ = S*p := by rw [hA,Matrix.one_mul]

/-- The primary zero-index bound can be expressed as a statement
about actual nilpotent vectors, avoiding polynomial projection
transport inside recursive quotient arguments. -/
theorem primary_nilpotent_vector_equiv {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (B P R D : Matrix ι ι K) (N k : ℕ)
    (hPR : P+R=1) (hBR : Commute B R) (hDL : D*B*R=R)
    (hnil : B^N*P=0) :
    B^k*P=0 ↔ ∀ z : ι → K, (∃ m : ℕ,(B^m)*ᵥz=0) → (B^k)*ᵥz=0 := by
  constructor
  · intro hk z ⟨m,hm⟩
    have hR : R*ᵥz=0 := by
      have hh := primary_left_inverse_pow B R D hBR hDL m
      rw [← hh,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hm,Matrix.mulVec_zero,Matrix.mulVec_zero]
    have hz : P*ᵥz=z := by
      have hh := congrArg (fun M : Matrix ι ι K => M*ᵥz) hPR
      simpa [Matrix.add_mulVec,hR] using hh
    rw [← hz,Matrix.mulVec_mulVec,hk,Matrix.zero_mulVec]
  · intro hk
    ext i j
    have hz : (B^N)*ᵥ(P.col j)=0 := by
      rw [← Matrix.mulVec_single_one P j]
      rw [Matrix.mulVec_mulVec,hnil,Matrix.zero_mulVec]
    have hh := hk (P.col j) ⟨N,hz⟩
    have he := congrFun hh i
    change (B^k*P) i j=0
    rw [Matrix.mul_apply]
    exact he


end RKResearch.Certified
