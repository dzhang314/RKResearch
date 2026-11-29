module

public import RKCert.ReviewedNative.DIRK11WeightedPrimitiveReads

@[expose] public section

/-! Ordinary degree-7 ghost primitive tests. These are the three
reconstructed V-source columns, with the one paid quartic/Jacobi
correction and the excised origin coordinate. -/
namespace RKResearch.Certified.Graded.DualMoment11.Jacobi

open Polynomial
open scoped Polynomial Matrix

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι]

theorem primitive_reverse_pair (D : K[X]) (j : ℕ) :
    ((j+1:ℕ):K) * integral01 (primitive D*(1-X)^j) = integral01 (D*(1-X)^(j+1)) := by
  let f : K[X] := primitive D
  let p : K[X] := 1-X
  have d : derivative (p^(j+1)) = C (-((j+1:ℕ):K))*p^j := by
    simp only [derivative_pow,Nat.add_sub_cancel,p,derivative_sub,derivative_one,derivative_X,
      zero_sub,map_neg]
    ring
  have e : (p^(j+1)).eval 1=0 := by simp [p,zero_pow (Nat.succ_ne_zero j)]
  have q := by_parts f (p^(j+1))
  rw [d,←mul_assoc,mul_comm f,←smul_eq_C_mul,smul_mul_assoc,map_smul,smul_eq_mul,
    derivative_primitive (f:=D),e,primitive_at_zero D,mul_zero,zero_mul,sub_self,zero_sub,neg_mul] at q
  exact neg_injective q

private theorem ortho_correction (j : ℕ) (j0 : 0<j) (j4 : j≤4) :
    integral01 ((X*J4 : K[X])*(1-X)^j)=0 := by
  let p : K[X] := 1-X
  have pe : p^j=p*p^(j-1) := by
    rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤j)]
  have D : (p^(j-1)).natDegree<4 := natDegree_pow_le.trans_lt (by
    have d : p.natDegree≤1 := (natDegree_sub_le _ _).trans (by simp)
    have := Nat.mul_le_mul_left (j-1) d
    omega)
  change integral01 ((X*J4 : K[X])*p^j)=0
  rw [pe]
  have e : (X*J4 : K[X])*(p*p^(j-1))=J4*weight*p^(j-1) := by
    unfold weight p
    ring
  rw [e,J4_orthogonal _ D]

/-- The high-level native primitive ghost moments follow from the
three short reverse V rows, exact eight ghost moments and the lower
weighted checks. The exceptional (m=4,k=3) read is intentionally
separate because it uses the two early Radau taps. -/
theorem ghost_primitive_read [DecidableEq ι] (A : Matrix ι ι K)
    (b g t : ι→K) (o : ι) (P : K[X]) (pdeg : P.natDegree≤3)
    (clock : ∀ i, nodes A i=1-t i) (origin : t o=1)
    (pure : ∀ q : K[X], q.natDegree≤10 → quad b t q=integral01 q)
    (ghost : ∀ q : K[X], q.natDegree≤7 → quad g t q=0)
    (k j : ℕ) (k2 : k≤2) (j0 : 0<j) (bound : k+j+1≤7)
    (T : K[X]) (Td : T.natDegree≤k+1)
    (ν a : K) (low : k<2→ν=0)
    (column : mat A.transpose ((g-b*nodal t P)*t^k) =
      g*nodal t T - b*nodal t (primitive (P*X^k)) +
        ν • (b*nodal t (X*J4)) + a • (Pi.single o 1))
    (wBirth : ∀ i, i+j+1≤10 → read b t i (birth A j)=0) :
    read g t k (birth A j)=0 := by
  let c : K[X] := 1-X
  let D : K[X] := P*X^k
  let V := g-b*nodal t P
  have dc : c.natDegree≤1 := (natDegree_sub_le _ _).trans (by simp)
  have pc (m : ℕ) : (c^m).natDegree≤m := natDegree_pow_le.trans
    ((Nat.mul_le_mul_left _ dc).trans_eq (Nat.mul_one _))
  have dg : D.natDegree≤k+3 := natDegree_mul_le.trans (by rw [natDegree_X_pow]; omega)
  have hW : quad b t ((primitive D)*c^j)=integral01 ((primitive D)*c^j) := by
    apply pure
    exact natDegree_mul_le.trans (by have := primitive_degree_le D; have := pc j; omega)
  have hG : quad g t (T*c^j)=0 := by
    apply ghost
    exact natDegree_mul_le.trans (by have := pc j; omega)
  have corr : ν*quad b t ((X*J4)*c^j)=0 := by
    by_cases kd : k<2
    · rw [low kd,zero_mul]
    · have dj : j≤4 := by omega
      have Jd : (J4 : K[X]).natDegree≤4 := by
        unfold J4; apply natDegree_sum_le_of_forall_le
        intro i _
        exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _ |>.trans (by have := i.isLt;omega))
      have bd : ((X*J4 : K[X])*c^j).natDegree≤10 := natDegree_mul_le.trans (by
        have e : (X*J4 : K[X]).natDegree≤5 := natDegree_mul_le.trans (by simp; omega)
        have := pc j
        omega)
      rw [pure _ bd,ortho_correction j j0 dj,mul_zero]
  have hc1 : quad g t (X^k*c^(j+1))=0 := by
    apply ghost
    exact natDegree_mul_le.trans (by have := pc (j+1); rw [natDegree_X_pow]; omega)
  have hc2 : quad b t (D*c^(j+1))=integral01 (D*c^(j+1)) := by
    apply pure
    exact natDegree_mul_le.trans (by have := pc (j+1); omega)
  have split (q : ι→K) :
      row (V*t^k) q = read g t k q - row (b*nodal t D) q := by
    have v : V*t^k=g*t^k-(b*nodal t D) := by
      ext i
      simp [V,D,nodal]
      ring
    rw [v]
    simp [read]
  have rV : row (V*t^k) (birth A j)=0 := by
    unfold birth
    rw [map_sub,map_smul,smul_eq_mul,transpose_read]
    change ((j+1:ℕ):K) * row (mat A.transpose (V*t^k)) ((nodes A)^j)
      -row (V*t^k) ((nodes A)^(j+1))=0
    rw [column,clock_nodal A t clock,clock_nodal A t clock]
    change ((j+1:ℕ):K) * row (g*nodal t T - b*nodal t (primitive D)
      + ν • (b*nodal t (X*J4)) + a • Pi.single o 1) (nodal t (c^j)) -
      row (V*t^k) (nodal t (c^(j+1)))=0
    have e : row (Pi.single o 1) (nodal t (c^j))=0 := by
      simp [single_dotProduct,nodal,c,origin,zero_pow (by omega : j≠0)]
    have subrow (u v x : ι→K) : row (u-v) x=row u x-row v x := by
      simp
    rw [row_left_add,row_left_add,subrow,row_left_smul,row_left_smul,
      weighted_quad,weighted_quad,weighted_quad,hG,hW,corr,e,mul_zero,add_zero,add_zero,
      split,read,←nodal_pow,weighted_quad,weighted_quad,hc1,hc2]
    have identity := primitive_reverse_pair D j
    change ((j+1:ℕ):K) * integral01 (primitive D*c^j) = _ at identity
    rw [zero_sub,zero_sub,mul_neg,identity,sub_self]
  have wp : row (b*nodal t D) (birth A j)=0 := by
    rw [polynomial_read b t (birth A j) D (k+4) (by omega)]
    apply Finset.sum_eq_zero
    intro i hi
    have lt := Finset.mem_range.mp hi
    rw [wBirth _ (by omega),mul_zero]
  rw [split,wp,sub_zero] at rV
  exact rV

end RKResearch.Certified.Graded.DualMoment11.Jacobi

#print axioms RKResearch.Certified.Graded.DualMoment11.Jacobi.ghost_primitive_read
