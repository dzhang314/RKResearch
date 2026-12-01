module
public import ERK12NativeCompletionZeroRead
public import ERKNativeShiftedEulerMonomial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- A genuine linear derivative flag with a missing model
read and at least three active distinct model labels is
impossible. The missing read forces zero top correction
in the actual commutator; the active reads force a constant
derivative multiplier. The contradiction is an exact
nonzero root of an anchored Euler polynomial. -/
theorem missing_support_linear_scalar_flag_false
    {M S : Finset K} (five : M.card=5) (sub : S⊆M) (three : 3 ≤ S.card)
    (D : K[X]) (mon : D.Monic) (Ddeg : D.natDegree=5)
    (root : ∀ x ∈ M,D.eval x=0)
    (nonzero : ∀ x ∈ M,x ≠ 0) (simple : ∀ x ∈ M,D.derivative.eval x ≠ 0)
    {a : K} {z : K→K} (active : ∀ x ∈ S,z x ≠ 0)
    {y : K} (ym : y ∈ M) (dead : z y=0) (F : AnchoredDerivativeFamily M a z 1) :
    False := by
  let U := F.liftPoly 1
  let Q := F.derivPoly 1
  let P := F.derivPoly X
  have qd : Q.natDegree ≤ 1 := F.derivDegree 1 (by simp)
  have pd : P.natDegree ≤ 1 := F.derivDegree X (by simp)
  have ud4 : U.natDegree ≤ 4 := F.liftDegree 1 (by simp)
  have comm (x : K) (hx : x ∈ M) :
      z x*P.eval x=x*(z x*Q.eval x)+(x-a)*z x-U.coeff 4*(x^2*D.derivative.eval x) := by
    have e := anchored_family_clock_commutator five D mon Ddeg root F nonzero
      (1:K[X]) (by simp) (by simp) hx
    simpa only [U,Q,P,mul_one,eval_one] using e
  have top0 : U.coeff 4=0 := by
    have h := comm y ym
    simp only [dead,zero_mul,mul_zero,zero_add,zero_sub] at h
    have z0 : U.coeff 4*(y^2*D.derivative.eval y)=0 := by linear_combination h
    exact (mul_eq_zero.mp z0).resolve_right (mul_ne_zero (pow_ne_zero 2 (nonzero y ym))
      (simple y ym))
  have u3 : U.natDegree ≤ 3 := natDegree_le_iff_coeff_eq_zero.mpr (fun i hi=>by
    by_cases i4 : i=4
    · rw [i4,top0]
    · exact coeff_eq_zero_of_natDegree_lt (by omega))
  have pq : P=(X:K[X])*Q+(X-C a) := by
    have bd : ((X:K[X])*Q+(X-C a)).natDegree ≤ 2 :=
      natDegree_add_le_of_degree_le
        (natDegree_mul_le.trans (by rw [natDegree_X]; omega))
        ((natDegree_X_sub_C _).le.trans (by decide))
    apply equal_poly_of_natDegree_lt_finite_grid S (by omega) (bd.trans_lt (by omega))
    intro x hx
    have e := comm x (sub hx)
    rw [top0,zero_mul,sub_zero] at e
    apply mul_left_cancel₀ (active x hx)
    simp only [eval_add,eval_mul,eval_sub,eval_C,eval_X]
    linear_combination e
  have q0 : Q.natDegree=0 := by
    by_cases zz : Q=0
    · rw [zz,natDegree_zero]
    have rwQ : (X:K[X])*Q=P-(X-C a) := by rw [pq,add_sub_cancel_right]
    have cap : ((X:K[X])*Q).natDegree ≤ 1 := by
      rw [rwQ]
      exact (natDegree_sub_le _ _).trans (max_le pd (natDegree_X_sub_C _).le)
    rw [natDegree_X_mul zz] at cap
    omega
  let lam : K := Q.coeff 0
  have isC : Q=C lam := eq_C_of_natDegree_eq_zero q0
  have value (x : K) (xm : x ∈ M) : x^2*U.eval x=(x-a)*z x := by
    simpa only [U,eval_one,mul_one] using F.liftRead 1 (by simp) x xm
  have U0 : U ≠ 0 := by
    have other : ∃ x ∈ S,x ≠ a := by
      by_contra no
      have sb : S⊆({a}:Finset K) := by
        intro x hx
        apply Finset.mem_singleton.mpr
        by_contra e
        exact no ⟨x,hx,e⟩
      have count := Finset.card_le_card sb
      rw [Finset.card_singleton] at count
      omega
    obtain ⟨x,xs,off⟩ := other
    intro zU
    have e := value x (sub xs)
    rw [zU,eval_zero,mul_zero] at e
    exact mul_ne_zero (sub_ne_zero.mpr off) (active x xs) e.symm
  let G := C (2:K)*U+X*U.derivative
  have g3 : G.natDegree ≤ 3 := by
    have left : (C (2:K)*U).natDegree ≤ 3 := (natDegree_C_mul_le _ _).trans u3
    have right : ((X:K[X])*U.derivative).natDegree ≤ 3 := by
      have cap := natDegree_mul_le (p:=(X:K[X])) (q:=U.derivative)
      rw [natDegree_X] at cap
      have hd := natDegree_derivative_le U
      omega
    exact natDegree_add_le_of_degree_le left right
  have lb : ((X-C a)*G).natDegree ≤ 4 := by
    apply natDegree_mul_le.trans
    rw [natDegree_X_sub_C]
    omega
  have rb : (C lam*(X*U)).natDegree ≤ 4 := by
    apply (natDegree_C_mul_le _ _).trans
    apply natDegree_mul_le.trans
    rw [natDegree_X]
    omega
  have law : (X-C a)*G=C lam*(X*U) := by
    apply equal_poly_of_natDegree_lt_finite_grid M (lb.trans_lt (by omega)) (rb.trans_lt (by omega))
    intro x xm
    have p := F.derivativeRead 1 (by simp) x xm
    change (((X:K[X])^2*U).derivative).eval x=z x*Q.eval x at p
    rw [isC,eval_C,anchored_lift_derivative_eval] at p
    simp only [G,eval_add,eval_mul,eval_sub,eval_C,eval_X]
    apply mul_left_cancel₀ (nonzero x xm)
    linear_combination (x-a)*p-lam*value x xm
  have az : a=0 := by
    by_contra az
    exact anchored_eigen_shift_ne_zero_false az U0 law
  have paid : G=C lam*U := by
    apply mul_left_cancel₀ (X_ne_zero : (X:K[X])≠0)
    rw [az,C_0,sub_zero] at law
    exact law.trans (by ring)
  have eig : (X-C (0:K))*U.derivative=C (lam-2)*U := by
    change C 2*U+X*U.derivative=C lam*U at paid
    rw [C_0,sub_zero,map_sub,sub_mul]
    linear_combination paid
  have read := value y ym
  rw [dead,mul_zero] at read
  have ur := (mul_eq_zero.mp read).resolve_left (pow_ne_zero 2 (nonzero y ym))
  exact nonzero y ym (root_of_shifted_euler_eq_shift U0 eig ur)

#print axioms missing_support_linear_scalar_flag_false
end
end RKResearch.Certified.Graded.ERK12
end
