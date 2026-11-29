module

public import RKCert.ReviewedNative.DIRK11GhostMoments
public import RKCert.ReviewedNative.DIRK11MovingClock
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! The actual weighted primitive reads from the five reverse
weighted rows of the D360 construction. The normalized reverse
abscissa is t=zX, so the physical clock is 1-t. -/
namespace RKResearch.Certified.Graded.DualMoment11.Jacobi

open Polynomial
open scoped Polynomial Matrix

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι]

abbrev nodal (t : ι→K) (q : K[X]) : ι→K := fun i => q.eval (t i)

omit [CharZero K] [Fintype ι] in
theorem clock_nodal (A : Matrix ι ι K) [Fintype ι] (t : ι→K)
    (clock : ∀ i, nodes A i=1-t i) (j : ℕ) :
    (nodes A)^j=nodal t ((1-X)^j) := by
  funext i
  simp only [nodal,Pi.pow_apply,clock,eval_pow,eval_sub,eval_X,eval_one]

omit [CharZero K] in
theorem weighted_quad (b t : ι→K) (q f : K[X]) :
    row (b*nodal t q) (nodal t f)=quad b t (q*f) := by
  rw [row_apply,quad_apply]
  apply Finset.sum_congr rfl
  intro i _
  change (b i*q.eval (t i))*f.eval (t i) = b i*(q*f).eval (t i)
  rw [eval_mul,mul_assoc]

omit [CharZero K] in
theorem transpose_read (A : Matrix ι ι K) (b v : ι→K) :
    row b (mat A v)=row (mat A.transpose b) v := by
  rw [row_apply,row_apply,mat_apply,mat_apply,
    dotProduct_comm (A.transpose *ᵥ b), Matrix.dotProduct_transpose_mulVec]

omit [CharZero K] in
theorem row_left_add (q r v : ι→K) : row (q+r) v=row q v+row r v := by
  simp only [row_apply,add_dotProduct]

omit [CharZero K] in
theorem row_left_smul (a : K) (q v : ι→K) : row (a•q) v=a*row q v := by
  simp only [row_apply,smul_dotProduct,smul_eq_mul]

omit [CharZero K] [Fintype ι] in
theorem nodal_pow (t : ι→K) (k : ℕ) : nodal t (X^k)=t^k := by
  funext i
  simp [nodal]

/-- The elementary beta integration identity for two exact monomial reads. -/
theorem beta_identity (k j : ℕ) :
    (((j+1:ℕ):K) * ((k+1:ℕ):K)⁻¹) * integral01 ((X:K[X])^(k+1)*(1-X)^j) =
      integral01 ((X:K[X])^k * (1-X)^(j+1)) := by
  let f : K[X] := X^(k+1)*(1-X)^(j+1)
  have d : derivative f =
      C ((k+1:ℕ):K)*(X^k*(1-X)^(j+1))-
      C ((j+1:ℕ):K)*(X^(k+1)*(1-X)^j) := by
    simp only [f,derivative_mul,derivative_pow,derivative_X,derivative_sub,derivative_one,
      zero_sub,Nat.add_sub_cancel]
    ring
  have h := integral01_derivative f
  have e0 : f.eval 0=0 := by simp [f,zero_pow (Nat.succ_ne_zero k)]
  have e1 : f.eval 1=0 := by simp [f,zero_pow (Nat.succ_ne_zero j)]
  rw [d,map_sub,←smul_eq_C_mul,←smul_eq_C_mul,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,e0,e1,sub_self,sub_eq_zero] at h
  apply (mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)) : _)
  rw [h]
  field_simp

/-- The ordinary weighted read is forced by the constructed reverse
row and the genuine ghost orthogonality. Its only degree constraint is
k+j+1≤10. -/
theorem weighted_birth_read (A : Matrix ι ι K) (b g t : ι→K)
    (clock : ∀ i, nodes A i=1-t i)
    (pure : ∀ q : K[X], q.natDegree≤10 → quad b t q=integral01 q)
    (ghost : ∀ q : K[X], q.natDegree≤7 → quad g t q=0)
    (k j : ℕ) (hk : k≤4) (hj : k+j+1≤10) (F : K[X])
    (small : k<2 → F=0) (bound : F.natDegree≤k-2)
    (column : mat A.transpose (b*t^k) =
       (((k+1:ℕ):K)⁻¹) • (b*t^(k+1)) + g*nodal t F) :
    read b t k (birth A j)=0 := by
  let p : K[X] := 1-X
  have pd : p.natDegree≤1 := (natDegree_sub_le _ _).trans (by simp)
  have dp (m : ℕ) : (p^m).natDegree≤m := natDegree_pow_le.trans
    ((Nat.mul_le_mul_left m pd).trans_eq (Nat.mul_one m))
  have d1 : ((X:K[X])^(k+1)*p^j).natDegree≤10 := natDegree_mul_le.trans
    (by have := dp j; rw [natDegree_X_pow]; omega)
  have d2 : ((X:K[X])^k*p^(j+1)).natDegree≤10 := natDegree_mul_le.trans
    (by have := dp (j+1); rw [natDegree_X_pow]; omega)
  have gd : quad g t (F*p^j)=0 := by
    by_cases h : k<2
    · simp [small h]
    · apply ghost
      exact natDegree_mul_le.trans (by have := dp j; omega)
  change row (b*t^k) (birth A j)=0
  unfold birth
  rw [map_sub,map_smul,smul_eq_mul,transpose_read,column,row_left_add,row_left_smul,
    clock_nodal A t clock,clock_nodal A t clock,←nodal_pow,weighted_quad,weighted_quad,
    ←nodal_pow,weighted_quad,gd,add_zero,pure _ d1,pure _ d2]
  rw [←mul_assoc,beta_identity,sub_self]

omit [CharZero K] in
/-- With the origin and one pure coordinate already zero, the five
weighted rows are a square Vandermonde test of the five remaining pure sites. -/
theorem weighted_five_support (b g t : ι→K) (o : ι)
    (S : SupportGeometry b g t o) (a : Fin 6) (v : ι→K)
    (origin : v o=0) (at_a : v (S.pure a)=0)
    (mom : ∀ k≤4, read b t k v=0) :
    ∀ i, b i*v i=0 := by
  let slots : Fin 5 ↪ ι := (Fin.succAboveEmb a).trans S.pure
  have gap : ∀ k l, k≠l → IsUnit (t (slots k)-t (slots l)) := by
    intro k l ne
    exact S.pureGap _ _ (fun h => ne ((Fin.succAboveEmb a).injective h))
  have cancel : (fun i => b i*v i)=0 := by
    apply moment_support_zero slots t _ gap
    · intro i out
      by_cases at_o : i=o
      · rw [at_o,origin,mul_zero]
      · by_cases other : i∈Set.range S.pure
        · obtain ⟨l,rfl⟩ := other
          by_cases h : l=a
          · subst l; rw [at_a,mul_zero]
          · obtain ⟨u,eq⟩ := Fin.exists_succAbove_eq h
            exact (out ⟨u, congrArg S.pure eq⟩).elim
        · rw [S.bOutside i at_o other,zero_mul]
    · intro k
      rw [←read_eq_moment]
      exact mom k (by have := k.isLt;omega)
  exact congrFun cancel

omit [CharZero K] in
/-- At the low primitives this supplies each weighted coordinate. -/
theorem weighted_birth_low (A : Matrix ι ι K) (b g t : ι→K) (o : ι)
    (S : SupportGeometry b g t o) (a : Fin 6)
    (j : ℕ) (origin : birth A j o=0) (at_a : birth A j (S.pure a)=0)
    (mom : ∀ k≤4, read b t k (birth A j)=0) :
    ∀ i, b i*birth A j i=0 :=
  weighted_five_support b g t o S a _ origin at_a mom

omit [CharZero K] in
/-- Expand one geometric moment of a polynomial into the finite list of
scalar moment reads, exactly with the coefficient ceiling used by Data. -/
theorem polynomial_read (q t v : ι→K) (F : K[X]) (n : ℕ)
    (degree : F.natDegree<n) :
    row (q*nodal t F) v=∑ i ∈ Finset.range n, F.coeff i * read q t i v := by
  rw [row_apply]
  nth_rewrite 1 [F.as_sum_range_C_mul_X_pow' degree]
  simp only [dotProduct,nodal,Pi.mul_apply,eval_finsetSum,eval_mul,eval_pow,eval_C,eval_X,
    Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [read,row_apply,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Pi.mul_apply,Pi.pow_apply]
  ring

/-- The five native weighted adjoint premises follow verbatim from
the five reverse-row identities with polynomial tests of degrees 0,1,2. -/
theorem native_weightedAdj (A : Matrix ι ι K) (b g t : ι→K)
    (k : ℕ) (F : K[X]) (bound : F.natDegree≤k-2) (small : k<2→F=0)
    (column : mat A.transpose (b*t^k) =
       (((k+1:ℕ):K)⁻¹) • (b*t^(k+1)) + g*nodal t F) :
    ∃ uw ug : ℕ→K, ∀ v : ι→K,
    read b t k (mat A v)=
      (∑ i ∈ Finset.range (k+2),uw i*read b t i v) +
      (∑ i ∈ Finset.range (k-1),ug i*read g t i v) := by
  classical
  let w : ℕ→K := fun i => if i=k+1 then ((k+1:ℕ):K)⁻¹ else 0
  refine ⟨w, F.coeff,?_⟩
  intro v
  change row (b*t^k) (mat A v) = _
  rw [transpose_read,column,row_left_add,row_left_smul]
  have wb : ((k+1:ℕ):K)⁻¹ * read b t (k+1) v =
      ∑ i ∈ Finset.range (k+2), w i*read b t i v := by
    rw [Finset.sum_eq_single (k+1)]
    · simp [w]
    · intro i _ ne; simp [w,ne]
    · simp
  rw [show row (b*t^(k+1)) v=read b t (k+1) v from rfl,wb]
  congr 1
  by_cases h : k<2
  · have e : nodal t (0:K[X])=0 := by funext i; simp [nodal]
    rw [small h,e,mul_zero,row_apply,zero_dotProduct]
    simp
  · exact polynomial_read g t v F (k-1) (by omega)

omit [CharZero K] in
/-- The origin correction is the only possible extra coordinate in
the two native short ghost adjoints. -/
theorem native_ghostAdj [DecidableEq ι] (A : Matrix ι ι K) (g t : ι→K) (o : ι)
    (k : ℕ) (F : K[X]) (a : K) (bound : F.natDegree≤k+1)
    (column : mat A.transpose (g*t^k) = a • (Pi.single o 1) + g*nodal t F) :
    ∃ ug : ℕ→K, ∃ az : K, ∀ v : ι→K,
      read g t k (mat A v)=az*v o + ∑ i ∈ Finset.range (k+2),ug i*read g t i v := by
  refine ⟨F.coeff,a,?_⟩
  intro v
  change row (g*t^k) (mat A v) = _
  rw [transpose_read,column,row_left_add,row_left_smul,polynomial_read g t v F (k+2) (by omega)]
  simp [single_dotProduct]


/-- Weighted evaluation of a polynomial, as a linear map. -/
noncomputable def mask (b t : ι→K) : K[X] →ₗ[K] (ι→K) :=
  LinearMap.pi fun i => b i • Polynomial.leval (t i)

omit [CharZero K] [Fintype ι] in
@[simp] theorem mask_apply (b t : ι→K) (F : K[X]) : mask b t F=b*nodal t F := by
  ext i
  simp [mask]

omit [CharZero K] in
private theorem primitive_pow (k : ℕ) :
    primitive ((X:K[X])^k)=(((k+1:ℕ):K)⁻¹) • X^(k+1) := by
  simpa only [←C_mul_X_pow_eq_monomial,C_1,one_mul,smul_eq_C_mul,mul_one] using
    (primitive_monomial (K:=K) k 1)

/-- Extend the five exact weighted source equations to a whole
degree-capped polynomial, with the same cap minus two on its ghost error. -/
theorem weighted_poly_transpose (A : Matrix ι ι K) (b g t : ι→K)
    (Q : K[X]) (n : ℕ) (n4 : n≤4) (dq : Q.natDegree≤n)
    (c : ∀ i : ℕ, i≤4 → ∃ F : K[X], F.natDegree ≤ i - 2 ∧
      mat A.transpose (b*t^i)=(((i+1:ℕ):K)⁻¹) • (b*t^(i+1)) + g*nodal t F) :
    ∃ D : K[X], D.natDegree≤n-2 ∧
      mat A.transpose (b*nodal t Q)=b*nodal t (primitive Q)+g*nodal t D := by
  classical
  let F : ℕ→K[X] := fun i => if h : i≤n then (c i (h.trans n4)).choose else 0
  let D : K[X] := ∑ i ∈ Finset.range (n+1),Q.coeff i • F i
  let M := mask b t
  let G := mask g t
  let L := (mat A.transpose).comp M
  let R := M.comp primitive
  have e (i : ℕ) (h : i≤n) : (F i).natDegree ≤ i - 2 ∧
      L (X^i)=R (X^i)+G (F i) := by
    have ee := (c i (h.trans n4)).choose_spec
    change _ ∧ mat A.transpose (M (X^i)) = M (primitive (X^i)) + G (F i)
    rw [show F i=(c i (h.trans n4)).choose by simp [F,h]]
    simpa only [primitive_pow,map_smul,mask_apply,M,G,nodal_pow] using ee
  have dd : D.natDegree≤n-2 := by
    unfold D
    apply natDegree_sum_le_of_forall_le
    intro i hi
    have il := Finset.mem_range.mp hi
    rw [smul_eq_C_mul]
    exact (natDegree_C_mul_le _ _).trans ((e i (by omega)).1.trans (by omega))
  refine ⟨D,dd,?_⟩
  have EQ : Q=∑ i∈Finset.range (n+1),Q.coeff i • (X^i) := by
    simpa only [smul_eq_C_mul] using Q.as_sum_range_C_mul_X_pow' (n:=n+1) (by omega)
  have QQ : L Q=R Q+G D := by
    calc
      _ = L (∑ i∈Finset.range (n+1),Q.coeff i • (X^i)) := congrArg L EQ
      _ = ∑ i∈Finset.range (n+1),Q.coeff i • (R (X^i)+G (F i)) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have il := Finset.mem_range.mp hi
        rw [map_smul,(e i (by omega)).2]
      _ = R Q+G D := by
        simp only [smul_add,Finset.sum_add_distrib]
        unfold D
        rw [map_sum]
        simp only [map_smul]
        congr 1
        calc
          _ = R (∑ x ∈ Finset.range (n + 1), Q.coeff x • X ^ x) := by
            simp only [map_sum,map_smul]
          _ = R Q := congrArg R EQ.symm
  simpa only [L,R,M,G,LinearMap.comp_apply,mask_apply] using QQ

/-- The short native ghost adjoint is forced by the same three V
equations and five weighted equations. No separately paid ghost rows
remain as input when k≤1. -/
theorem ghostAdj_of_weightedV [DecidableEq ι] (A : Matrix ι ι K) (b g t : ι→K)
    (o : ι) (P : K[X]) (pd : P.natDegree≤3) (k : ℕ) (k1 : k≤1)
    (W : ∀ i : ℕ, i≤4 → ∃ F : K[X], F.natDegree ≤ i - 2 ∧
      mat A.transpose (b*t^i)=(((i+1:ℕ):K)⁻¹) • (b*t^(i+1)) + g*nodal t F)
    (T : K[X]) (v : K) (dt : T.natDegree≤k+1)
    (V : mat A.transpose ((g-b*nodal t P)*t^k) =
      g*nodal t T-b*nodal t (primitive (P*X^k))+v • Pi.single o 1) :
    ∃ F : K[X], ∃ az : K, F.natDegree≤k+1 ∧
      mat A.transpose (g*t^k)=az • Pi.single o 1+g*nodal t F := by
  let Q : K[X] := P*X^k
  have qd : Q.natDegree≤k+3 := natDegree_mul_le.trans (by rw [natDegree_X_pow];omega)
  obtain ⟨D,dd,w⟩ := weighted_poly_transpose A b g t Q (k+3) (by omega) qd W
  have d2 : D.natDegree ≤ k + 1 := by omega
  have cd : (T+D).natDegree≤k+1 := by
    simpa only [max_self] using natDegree_add_le_of_le dt d2
  refine ⟨T+D,v,cd,?_⟩
  have e : g*t^k=(g-b*nodal t P)*t^k+b*nodal t Q := by
    ext i
    simp [nodal,Q]
    ring
  rw [e,map_add,V,w]
  ext i
  simp [nodal,Q]
  ring

end RKResearch.Certified.Graded.DualMoment11.Jacobi

#print axioms RKResearch.Certified.Graded.DualMoment11.Jacobi.weighted_birth_read
#print axioms RKResearch.Certified.Graded.DualMoment11.Jacobi.weighted_birth_low
#print axioms RKResearch.Certified.Graded.DualMoment11.Jacobi.native_weightedAdj
#print axioms RKResearch.Certified.Graded.DualMoment11.Jacobi.native_ghostAdj
#print axioms RKResearch.Certified.Graded.DualMoment11.Jacobi.ghostAdj_of_weightedV
