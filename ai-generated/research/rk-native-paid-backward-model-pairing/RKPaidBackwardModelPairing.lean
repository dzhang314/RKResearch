module

public import RKCert.ReviewedNative.BufferedClockLeakage
public import RKCert.ReviewedNative.GradedProducts

@[expose] public section

/-! # Formal backward primitive pairing in genuine rooted grades -/
namespace RKResearch.Certified.Graded
open RKResearch Polynomial Reverse
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {ι : Type*} [Fintype ι]
variable {A : Matrix ι ι K} {b : ι→K} {p : ℕ}

/-- The polynomial primitive evaluated at one, with no analysis
or positivity hypothesis. -/
def formalUnitMoment (P : K[X]) : K := (primitive P).eval 1

/-- The unique backward primitive vanishing at one. -/
def paidBackwardPolynomial (P : K[X]) : K[X] :=
  Polynomial.C (formalUnitMoment P)-primitive P

private theorem derivative_formal_primitive (P : K[X]) :
    (primitive P).derivative=P := by
  ext n
  rw [coeff_derivative,primitive_coeff_succ]
  have h : ((n+1:ℕ):K)≠0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  simpa only [Nat.cast_add,Nat.cast_one] using div_mul_cancel₀ (P.coeff n) h

/-- Exact algebraic integration by parts for the native primitive. -/
theorem formal_unit_moment_by_parts (P Q : K[X]) :
    formalUnitMoment (P*primitive Q)=formalUnitMoment (paidBackwardPolynomial P*Q) := by
  have h0 : (primitive P*primitive Q).coeff 0=0 := by
    rw [coeff_zero_eq_eval_zero,eval_mul,←coeff_zero_eq_eval_zero,primitive_coeff_zero,zero_mul]
  have id := primitive_derivative (primitive P*primitive Q) h0
  rw [derivative_mul,derivative_formal_primitive,derivative_formal_primitive,map_add] at id
  have sum : formalUnitMoment (P*primitive Q)+formalUnitMoment (primitive P*Q)=
      formalUnitMoment P*formalUnitMoment Q := by
    simpa only [formalUnitMoment,eval_add,eval_mul] using
      congrArg (fun f : K[X]=>f.eval 1) id
  have evalBack : formalUnitMoment (paidBackwardPolynomial P*Q)=
      formalUnitMoment P*formalUnitMoment Q-formalUnitMoment (primitive P*Q) := by
    simp only [paidBackwardPolynomial,sub_mul,←Polynomial.smul_eq_C_mul,formalUnitMoment,
      map_sub,map_smul,eval_sub,eval_smul,smul_eq_mul]
  exact (eq_sub_iff_add_eq.mpr sum).trans evalBack.symm

omit [CharZero K] in
/-- A genuine numerical vector with zero-model error has exactly the
ordinary scalar model's unit moment at the paid grade. -/
theorem paid_model_unit_moment (ho : HasOrder p A b) {n : ℕ} (pay : n+1≤p)
    {v : ι→K} {P : K[X]} (d : P.natDegree≤n) (shape : v-evalNodes A P∈zeroSpace A n) :
    row b v=formalUnitMoment P := by
  have hp := LinearMap.mem_ker.mp
    (probe_zeroSpace (j:=n) (k:=0) ho (by omega) shape)
  rw [map_sub,sub_eq_zero] at hp
  have h := probe_evalNodes ho P 0 (by omega)
  rw [pow_zero,one_mul] at h
  simpa only [probe,pow_zero,mul_one,formalUnitMoment] using hp.trans h

omit [CharZero K] in
private theorem paid_model_numeric {n : ℕ} {v : ι→K} {P : K[X]}
    (d : P.natDegree≤n) (shape : v-evalNodes A P∈zeroSpace A n) :
    v∈treeSpace A n := by
  have e : v=(v-evalNodes A P)+evalNodes A P := by abel
  rw [e]
  exact (treeSpace A n).add_mem (zeroSpace_le_treeSpace A n shape)
    (evalNodes_mem_treeSpace A P d)

omit [CharZero K] in
private theorem paid_model_product (ho : HasOrder p A b) {m n : ℕ}
    (pm : m+1≤p) (pn : n+1≤p)
    {u v : ι→K} {P Q : K[X]}
    (pd : P.natDegree≤m) (qd : Q.natDegree≤n)
    (hU : u-evalNodes A P∈zeroSpace A m) (hV : v-evalNodes A Q∈zeroSpace A n) :
    u*v-evalNodes A (P*Q)∈zeroSpace A (m+n) := by
  have e : evalNodes A (P*Q)=evalNodes A P*evalNodes A Q := by
    ext i
    simp only [evalNodes_apply,eval_mul,Pi.mul_apply]
  have split : u*v-evalNodes A (P*Q)=
      (u-evalNodes A P)*v+evalNodes A P*(v-evalNodes A Q) := by
    rw [e]
    ring
  have first := zeroSpace_mul_treeSpace ho pn hU (paid_model_numeric qd hV)
  have second := zeroSpace_mul_treeSpace ho pm hV (evalNodes_mem_treeSpace A P pd)
  rw [split,mul_comm (evalNodes A P) (v-evalNodes A Q)]
  exact (zeroSpace A (m+n)).add_mem first
    (by simpa only [Nat.add_comm n m] using second)

private theorem paid_model_advance {n : ℕ} {v : ι→K} {Q : K[X]}
    (qd : Q.natDegree≤n) (hV : v-evalNodes A Q∈zeroSpace A n) :
    mat A v-evalNodes A (primitive Q)∈zeroSpace A (n+1) := by
  have f := mat_zeroSpace_charZero A n hV
  change mat A (v-evalNodes A Q)∈zeroSpace A (n+1) at f
  rw [map_sub] at f
  have z := primitive_defect A Q qd
  have e : mat A v-evalNodes A (primitive Q)=
      (mat A v-mat A (evalNodes A Q))+
        (mat A (evalNodes A Q)-evalNodes A (primitive Q)) := by abel
  rw [e]
  exact (zeroSpace A (n+1)).add_mem f z

/-- Move a genuine matrix advance from the numerical input to the
backward primitive on the scalar model of the other factor. The
total rooted grade of both expressions is at most m+n+1. -/
theorem paid_backward_model_pairing (ho : HasOrder p A b) {m n : ℕ} (pay : m+n+2≤p)
    {u v : ι→K} {P Q : K[X]}
    (pd : P.natDegree≤m) (qd : Q.natDegree≤n)
    (hU : u-evalNodes A P∈zeroSpace A m) (hV : v-evalNodes A Q∈zeroSpace A n) :
    row b (u*mat A v)=row b (evalNodes A (paidBackwardPolynomial P)*v) := by
  have hp : (paidBackwardPolynomial P).natDegree≤m+1 := by
    unfold paidBackwardPolynomial
    exact (natDegree_sub_le _ _).trans
      (max_le (by simp) (primitive_natDegree_le pd))
  have hn : (primitive Q).natDegree≤n+1 := primitive_natDegree_le qd
  have fitL := paid_model_product ho (m:=m) (n:=n+1) (by omega) (by omega)
    pd hn hU (paid_model_advance qd hV)
  have triv : evalNodes A (paidBackwardPolynomial P)-evalNodes A (paidBackwardPolynomial P)∈
      zeroSpace A (m+1) := by rw [sub_self]; exact (zeroSpace A _).zero_mem
  have fitR := paid_model_product ho (m:=m+1) (n:=n) (by omega) (by omega)
    hp qd triv hV
  calc
    row b (u*mat A v) = formalUnitMoment (P*primitive Q) :=
      paid_model_unit_moment ho (by omega) (natDegree_mul_le_of_le pd hn) fitL
    _ = formalUnitMoment (paidBackwardPolynomial P*Q) := formal_unit_moment_by_parts P Q
    _ = row b (evalNodes A (paidBackwardPolynomial P)*v) :=
      (paid_model_unit_moment ho (by omega) (natDegree_mul_le_of_le hp qd) fitR).symm

/-- A literal coordinate in the genuine numerical grade supplies its
own scalar model. This version needs no separate model hypothesis for
the coordinate and gives the actual physical backward primitive. -/
theorem paid_backward_coordinate_pairing {s : ℕ} {T : Matrix (Fin (s+1)) (Fin (s+1)) K}
    {b : Fin (s+1)→K} (ho : HasOrder p T b) {m n : ℕ} (pay : m+n+2≤p)
    {u : Fin (s+1)→K} {P : K[X]} (pd : P.natDegree≤m)
    (hU : u-evalNodes T P∈zeroSpace T m)
    {i : Fin (s+1)} (hI : coordinate (K:=K) i∈treeSpace T n) :
    row b (u*mat T (coordinate i))=b i*(paidBackwardPolynomial P).eval (nodes T i) := by
  rw [treeSpace_coeff_sup ho (q:=n) (by omega)] at hI
  obtain ⟨v,hv,w,hw,h⟩ := Submodule.mem_sup.mp hI
  obtain ⟨Q,qd,eq⟩ := exists_polynomial_of_coeff_range hv
  have hV : coordinate (K:=K) i-evalNodes T Q∈zeroSpace T n := by
    rw [←h,eq,add_sub_cancel_left]
    exact hw
  rw [paid_backward_model_pairing ho pay pd qd hU hV]
  have e : evalNodes T (paidBackwardPolynomial P)*coordinate (K:=K) i=
      (paidBackwardPolynomial P).eval (nodes T i) • coordinate (K:=K) i := by
    classical
    ext j
    by_cases ji : j=i
    · subst j
      simp [coordinate]
    · simp [coordinate,ji]
  rw [e,map_smul,row_coordinate,smul_eq_mul,mul_comm]

#print axioms formal_unit_moment_by_parts
#print axioms paid_model_unit_moment
#print axioms paid_backward_model_pairing
#print axioms paid_backward_coordinate_pairing

end
end RKResearch.Certified.Graded
