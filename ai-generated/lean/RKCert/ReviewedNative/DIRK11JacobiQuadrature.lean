module

public import RKCert.ReviewedNative.DIRK11SupportGeometry
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

@[expose] public section

/-! The eleven scalar quadratures of the characteristic-zero D360 layout.
All integrations below are algebraic linear maps on polynomials. -/
namespace RKResearch.Certified.Graded.DualMoment11.Jacobi

open Polynomial
open scoped Polynomial Matrix

variable {K : Type*} [Field K] [CharZero K]

/-- Algebraic integration on [0,1]; no completeness or positivity is used. -/
noncomputable def integral01 : K[X] →ₗ[K] K :=
  Polynomial.lsum fun n => LinearMap.mulLeft K ((n+1 : ℕ) : K)⁻¹

omit [CharZero K] in
@[simp] theorem integral01_monomial (k : ℕ) (a : K) :
    integral01 (monomial k a) = ((k+1 : ℕ) : K)⁻¹ * a := by
  simp [integral01, Polynomial.sum_monomial_index]

omit [CharZero K] in
@[simp] theorem integral01_pow (k : ℕ) :
    integral01 (X^k : K[X]) = ((k+1 : ℕ) : K)⁻¹ := by
  simpa only [integral01_monomial, mul_one, ← C_mul_X_pow_eq_monomial, C_1, one_mul] using
    (integral01_monomial (K:=K) k 1)

def coeff4 : Fin 5 → ℤ := ![1, -14, 56, -84, 42]
def coeff5 : Fin 6 → ℤ := ![-1, 20, -120, 300, -330, 132]

/-- The exact shifted Jacobi polynomials used in the D360 projection. -/
noncomputable def J4 : K[X] := ∑ i : Fin 5, C (coeff4 i : K) * X^(i:ℕ)
noncomputable def J5 : K[X] := ∑ i : Fin 6, C (coeff5 i : K) * X^(i:ℕ)
noncomputable def weight : K[X] := X*(1-X)

private theorem integral01_term (a : K) (i j : ℕ) :
    integral01 ((C a*X^i)*weight*X^j) =
      a*(((i+j+2 : ℕ) : K)⁻¹-((i+j+3 : ℕ):K)⁻¹) := by
  have h : (C a*X^i)*(weight : K[X])*X^j =
      C a*X^(i+j+1)-C a*X^(i+j+2) := by
    rw [weight]
    simp only [mul_sub, mul_one, sub_mul, pow_add, pow_one]
    ring
  rw [h,map_sub, C_mul_X_pow_eq_monomial,C_mul_X_pow_eq_monomial,
    integral01_monomial,integral01_monomial]
  ring

private theorem J4_monomial (k : Fin 4) :
    integral01 ((J4 : K[X])*weight*X^(k:ℕ))=0 := by
  simp only [J4,Finset.sum_mul,map_sum,integral01_term]
  fin_cases k <;> norm_num [coeff4,Fin.sum_univ_succ]

private theorem J5_monomial (k : Fin 4) :
    integral01 ((J5 : K[X])*weight*X^(k:ℕ))=0 := by
  simp only [J5,Finset.sum_mul,map_sum,integral01_term]
  fin_cases k <;> norm_num [coeff5,Fin.sum_univ_succ]

omit [CharZero K] in
/-- A finite list of monomial identities gives the full polynomial identity. -/
theorem by_monomials {L M : K[X] →ₗ[K] K} {n : ℕ}
    (eq : ∀ k<n, L (X^k)=M (X^k)) (q : K[X]) (hq : q.natDegree<n) :
    L q = M q := by
  rw [q.as_sum_range_C_mul_X_pow' hq, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← smul_eq_C_mul,map_smul,map_smul,eq _ (Finset.mem_range.mp hk)]

private noncomputable def multiply (p : K[X]) : K[X] →ₗ[K] K[X] where
  toFun q := p*q
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := by simp

omit [CharZero K] in
@[simp] private theorem multiply_apply (p q : K[X]) : multiply p q = p*q := rfl

theorem J4_orthogonal (q : K[X]) (dq : q.natDegree<4) :
    integral01 ((J4 : K[X])*weight*q)=0 := by
  have := by_monomials (L:=integral01.comp (multiply (J4*weight))) (M:=0)
    (fun k hk => J4_monomial ⟨k,hk⟩) q dq
  exact this

theorem J5_orthogonal (q : K[X]) (dq : q.natDegree<4) :
    integral01 ((J5 : K[X])*weight*q)=0 := by
  have := by_monomials (L:=integral01.comp (multiply (J5*weight))) (M:=0)
    (fun k hk => J5_monomial ⟨k,hk⟩) q dq
  exact this

/-- The live Jacobi pencil for the five non-endpoint pure abscissae. -/
noncomputable def pencil (z : K) : K[X] := C (J4.eval z)*J5-C (J5.eval z)*J4

/-- Signed or positive rules are both covered. -/
noncomputable def quad {ι : Type*} [Fintype ι] (w t : ι → K) : K[X] →ₗ[K] K :=
  ∑ i, w i • Polynomial.leval (t i)

omit [CharZero K] in
@[simp] theorem quad_apply {ι : Type*} [Fintype ι] (w t : ι → K) (q : K[X]) :
    quad w t q = ∑ i, w i*q.eval (t i) := by
  simp [quad,LinearMap.sum_apply]

/-- Normalized physical donor clocks are c = 1-t, where t = zX. The
seven cardinal moments imply exactly the eleven weighted scalar
quadratures whenever the monic ordinary nodal polynomial is a
nonzero multiple of X(1-X) times the actual Jacobi pencil. -/
theorem eleven_quadratures {ι : Type*} [Fintype ι] (w t : ι → K)
    (z s : K) (P : K[X]) (pm : P.Monic) (pd : P.natDegree=7)
    (hp : P = C s * weight * pencil z)
    (vanish : ∀ i, w i=0 ∨ P.eval (t i)=0)
    (small : ∀ k<7, quad w t (X^k)=integral01 (X^k))
    (q : K[X]) (dq : q.natDegree≤10) : quad w t q=integral01 q := by
  let a := q /ₘ P
  let b := q %ₘ P
  have hq : b+P*a=q := modByMonic_add_div _ _
  have db : b.natDegree<7 := by
    rw [←pd]
    exact natDegree_modByMonic_lt _ pm (by intro e; simp [e] at pd)
  have da : a.natDegree<4 := by
    change (q /ₘ P).natDegree<4
    rw [natDegree_divByMonic _ pm,pd]
    omega
  have qb : quad w t b=integral01 b := by_monomials small _ db
  have qa : quad w t (P*a)=0 := by
    rw [quad_apply]
    apply Finset.sum_eq_zero
    intro i _
    rcases vanish i with h | h <;> simp [h]
  have ia : integral01 (P*a)=0 := by
    rw [hp,pencil]
    have expand :
        C s * weight * (C (J4.eval z)*J5-C (J5.eval z)*J4) * a =
        C (s*J4.eval z)*(J5*weight*a)-C (s*J5.eval z)*(J4*weight*a) := by
      rw [C_mul,C_mul]
      ring
    rw [expand,map_sub,← smul_eq_C_mul,← smul_eq_C_mul,map_smul,map_smul,
      J5_orthogonal _ da,J4_orthogonal _ da]
    simp
  rw [←hq,map_add,map_add,qb,qa,ia]

/-- Exact scalar change of variable for the eleven powers used below. -/
private theorem integral01_reverse_fin (m : Fin 11) :
    integral01 ((1-X)^(m:ℕ) : K[X]) = (((m:ℕ)+1 : ℕ) : K)⁻¹ := by
  have I (u : ℕ) (a : K) : integral01 (C a*X^u)=((u+1 : ℕ):K)⁻¹*a := by
    rw [C_mul_X_pow_eq_monomial,integral01_monomial]
  fin_cases m
  · have h : (1-X)^0 = ((C (1 : K))*X^0 : K[X]) := by
      simp
    change integral01 ((1-X)^0 : K[X]) = (((0+1 : ℕ):K))⁻¹
    rw [h,I]
    norm_num
  · have h : (1-X)^1 = ((C (1 : K))*X^0 + (C (-1 : K))*X^1 : K[X]) := by
      simp only [map_neg, map_one]; ring
    change integral01 ((1-X)^1 : K[X]) = (((1+1 : ℕ):K))⁻¹
    rw [h]
    simp only [map_add,I]
    norm_num
  · have h : (1-X)^2 = ((C (1 : K))*X^0 + (C (-2 : K))*X^1 + (C (1 : K))*X^2 : K[X]) := by
      simp only [map_ofNat, map_neg, map_one]; ring
    change integral01 ((1-X)^2 : K[X]) = (((2+1 : ℕ):K))⁻¹
    rw [h]
    simp only [map_add,I]
    norm_num
  · have h : (1-X)^3 = ((C (1 : K))*X^0 + (C (-3 : K))*X^1 + (C (3 : K))*X^2 + (C (-1 : K))*X^3 : K[X]) := by
      simp only [map_ofNat, map_neg, map_one]; ring
    change integral01 ((1-X)^3 : K[X]) = (((3+1 : ℕ):K))⁻¹
    rw [h]
    simp only [map_add,I]
    norm_num
  · have h : (1-X)^4 = ((C (1 : K))*X^0 + (C (-4 : K))*X^1 + (C (6 : K))*X^2 + (C (-4 : K))*X^3 + (C (1 : K))*X^4 : K[X]) := by
      simp only [map_ofNat, map_neg, map_one]; ring
    change integral01 ((1-X)^4 : K[X]) = (((4+1 : ℕ):K))⁻¹
    rw [h]
    simp only [map_add,I]
    norm_num
  · have h : (1-X)^5 = ((C (1 : K))*X^0 + (C (-5 : K))*X^1 + (C (10 : K))*X^2 + (C (-10 : K))*X^3 + (C (5 : K))*X^4 + (C (-1 : K))*X^5 : K[X]) := by
      simp only [map_ofNat, map_neg, map_one]; ring
    change integral01 ((1-X)^5 : K[X]) = (((5+1 : ℕ):K))⁻¹
    rw [h]
    simp only [map_add,I]
    norm_num
  · have h : (1-X)^6 = ((C (1 : K))*X^0 + (C (-6 : K))*X^1 + (C (15 : K))*X^2 + (C (-20 : K))*X^3 + (C (15 : K))*X^4 + (C (-6 : K))*X^5 + (C (1 : K))*X^6 : K[X]) := by
      simp only [map_ofNat, map_neg, map_one]; ring
    change integral01 ((1-X)^6 : K[X]) = (((6+1 : ℕ):K))⁻¹
    rw [h]
    simp only [map_add,I]
    norm_num
  · have h : (1-X)^7 = ((C (1 : K))*X^0 + (C (-7 : K))*X^1 + (C (21 : K))*X^2 + (C (-35 : K))*X^3 + (C (35 : K))*X^4 + (C (-21 : K))*X^5 + (C (7 : K))*X^6 + (C (-1 : K))*X^7 : K[X]) := by
      simp only [map_ofNat, map_neg, map_one]; ring
    change integral01 ((1-X)^7 : K[X]) = (((7+1 : ℕ):K))⁻¹
    rw [h]
    simp only [map_add,I]
    norm_num
  · have h : (1-X)^8 = ((C (1 : K))*X^0 + (C (-8 : K))*X^1 + (C (28 : K))*X^2 + (C (-56 : K))*X^3 + (C (70 : K))*X^4 + (C (-56 : K))*X^5 + (C (28 : K))*X^6 + (C (-8 : K))*X^7 + (C (1 : K))*X^8 : K[X]) := by
      simp only [map_ofNat, map_neg, map_one]; ring
    change integral01 ((1-X)^8 : K[X]) = (((8+1 : ℕ):K))⁻¹
    rw [h]
    simp only [map_add,I]
    norm_num
  · have h : (1-X)^9 = ((C (1 : K))*X^0 + (C (-9 : K))*X^1 + (C (36 : K))*X^2 + (C (-84 : K))*X^3 + (C (126 : K))*X^4 + (C (-126 : K))*X^5 + (C (84 : K))*X^6 + (C (-36 : K))*X^7 + (C (9 : K))*X^8 + (C (-1 : K))*X^9 : K[X]) := by
      simp only [map_ofNat, map_neg, map_one]; ring
    change integral01 ((1-X)^9 : K[X]) = (((9+1 : ℕ):K))⁻¹
    rw [h]
    simp only [map_add,I]
    norm_num
  · have h : (1-X)^10 = ((C (1 : K))*X^0 + (C (-10 : K))*X^1 + (C (45 : K))*X^2 + (C (-120 : K))*X^3 + (C (210 : K))*X^4 + (C (-252 : K))*X^5 + (C (210 : K))*X^6 + (C (-120 : K))*X^7 + (C (45 : K))*X^8 + (C (-10 : K))*X^9 + (C (1 : K))*X^10 : K[X]) := by
      simp only [map_ofNat, map_neg, map_one]; ring
    change integral01 ((1-X)^10 : K[X]) = (((10+1 : ℕ):K))⁻¹
    rw [h]
    simp only [map_add,I]
    norm_num

/-- The exact native D360 scalar premise, with physical row sum
c_i=1-t_i, follows from the seven cardinal weighted equations. -/
theorem native_scalar {ι : Type*} [Fintype ι] (A : Matrix ι ι K) (b t : ι → K)
    (z s : K) (P : K[X]) (pm : P.Monic) (pd : P.natDegree=7)
    (hp : P = C s*weight*pencil z)
    (vanish : ∀ i, b i=0 ∨ P.eval (t i)=0)
    (small : ∀ k<7, quad b t (X^k)=integral01 (X^k))
    (clock : ∀ i, nodes A i=1-t i) (k : ℕ) (hk : k<11) :
    ((k+1 : ℕ):K)*row b ((nodes A)^k)=1 := by
  have d : ((1-X : K[X])^k).natDegree≤10 := by
    have h : (1-X : K[X]).natDegree≤1 := by
      exact (natDegree_sub_le 1 X).trans (by simp)
    exact natDegree_pow_le.trans (by
      calc
        k*(1-X : K[X]).natDegree ≤ k*1 := Nat.mul_le_mul_left _ h
        _ ≤ 10 := by omega)
  have eq := eleven_quadratures b t z s P pm pd hp vanish small _ d
  rw [quad_apply,integral01_reverse_fin ⟨k,hk⟩] at eq
  have read : row b ((nodes A)^k) = ((k+1 : ℕ):K)⁻¹ := by
    rw [row_apply]
    simpa only [dotProduct, Pi.pow_apply,clock,eval_pow,eval_sub,eval_X,eval_one] using eq
  rw [read,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))]


/-- Square solve of the seven cardinal values; there is no assumption on
the sign of the weights. In this ordering the Vandermonde is transposed. -/
noncomputable def seven_weights (t : Fin 7 → K) : Fin 7 → K :=
  (Matrix.vandermonde t).transpose⁻¹ *ᵥ
    fun k : Fin 7 => (((k:ℕ)+1 : ℕ):K)⁻¹

omit [CharZero K] in
theorem seven_weights_spec (t : Fin 7 → K) (distinct : Function.Injective t)
    (k : Fin 7) : quad (seven_weights t) t (X^(k:ℕ))=integral01 (X^(k:ℕ)) := by
  let V := (Matrix.vandermonde t).transpose
  have hu : IsUnit V.det := by
    rw [show V.det=(Matrix.vandermonde t).det from Matrix.det_transpose _]
    exact isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr distinct)
  have h : V *ᵥ seven_weights t = fun k : Fin 7 => (((k:ℕ)+1 : ℕ):K)⁻¹ := by
    change V *ᵥ (V⁻¹ *ᵥ _) = _
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hu,Matrix.one_mulVec]
  simpa only [quad_apply,integral01_pow,eval_pow,eval_X, Matrix.mulVec_apply_eq_sum,
    Matrix.transpose_apply,Matrix.vandermonde_apply,mul_comm,V] using congrFun h k

/-- The seven pure clocks may be placed in any ambient tableau, with
zero weights outside the seven selected nodes. -/
noncomputable def extend_weights {ι : Type*} (s : Fin 7 ↪ ι) (t : ι → K) (i : ι) : K := by
  classical
  exact if h : i∈Set.range s then seven_weights (t ∘ s) h.choose else 0

omit [CharZero K] in
theorem extend_weights_on {ι : Type*} (s : Fin 7 ↪ ι) (t : ι → K) (j : Fin 7) :
    extend_weights s t (s j) = seven_weights (t ∘ s) j := by
  classical
  let h : s j∈Set.range s := ⟨j,rfl⟩
  rw [extend_weights,dite_eq_left h,s.injective h.choose_spec]

omit [CharZero K] in
theorem extend_weights_off {ι : Type*} (s : Fin 7 ↪ ι) (t : ι → K)
    (i : ι) (hi : i∉Set.range s) : extend_weights s t i=0 := by
  classical
  rw [extend_weights,dite_eq_right hi]

theorem extend_weights_spec {ι : Type*} [Fintype ι] (s : Fin 7 ↪ ι) (t : ι → K)
    (distinct : Function.Injective (t ∘ s))
    (k : ℕ) (hk : k<7) : quad (extend_weights s t) t (X^k)=integral01 (X^k) := by
  classical
  rw [quad_apply]
  calc
    _ = ∑ i ∈ Finset.univ.map s, extend_weights s t i * (X^k).eval (t i) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      rw [extend_weights_off s t i (fun ⟨j,hj⟩ =>
        hi (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,hj⟩)),zero_mul]
    _ = quad (seven_weights (t ∘ s)) (t ∘ s) (X^k) := by
      rw [Finset.sum_map,quad_apply]
      exact Finset.sum_congr rfl (fun i _ => by rw [extend_weights_on]; rfl)
    _ = _ := seven_weights_spec _ distinct ⟨k,hk⟩

/-- This is the scalar premise of the native flag for the actual
chosen-weight construction, not a further quadrature assumption. -/
theorem solved_scalar {ι : Type*} [Fintype ι] (A : Matrix ι ι K)
    (slots : Fin 7 ↪ ι) (t : ι → K) (inj : Function.Injective (t ∘ slots))
    (z s : K) (P : K[X]) (pm : P.Monic) (pd : P.natDegree=7) (hp : P = C s*weight*pencil z)
    (pureRoots : ∀ j, P.eval (t (slots j))=0)
    (clock : ∀ i, nodes A i=1-t i) (k : ℕ) (hk : k<11) :
    ((k+1 : ℕ):K)*row (extend_weights slots t) ((nodes A)^k)=1 := by
  apply native_scalar A (extend_weights slots t) t z s P pm pd hp ?_
    (extend_weights_spec slots t inj) clock k hk
  intro i
  by_cases hi : i∈Set.range slots
  · obtain ⟨j,rfl⟩ := hi
    exact Or.inr (pureRoots j)
  · exact Or.inl (extend_weights_off slots t i hi)

end RKResearch.Certified.Graded.DualMoment11.Jacobi

#print axioms RKResearch.Certified.Graded.DualMoment11.Jacobi.solved_scalar
