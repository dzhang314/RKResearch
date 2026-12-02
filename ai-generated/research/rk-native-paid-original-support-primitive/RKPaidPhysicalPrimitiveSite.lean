module

public import RKPaidBackwardModelPairing
public import RKCert.ReviewedNative.CausalStage

@[expose] public section

/-! # Exact primitive zeros at first or last original support -/
namespace RKResearch.Certified.Graded
open RKResearch Polynomial Reverse
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- A strict original row with no earlier input support reads the
zero formal primitive of any paid model, provided the advanced
pure grade vanishes at this precise ordinary stage. -/
theorem paid_causal_primitive_zero {s m : ℕ} {A : Matrix (Fin s) (Fin s) K}
    (strict : ∀ i j,i≤j → A i j=0) {j : Fin s}
    {v : Fin s→K} {P : K[X]} (pd : P.natDegree≤m)
    (model : v-evalNodes A P∈zeroSpace A m)
    (before : ∀ i,i<j → v i=0)
    (pure : ∀ f∈zeroSpace A (m+1),f j=0) :
    (primitive P).eval (nodes A j)=0 := by
  have a0 : mat A v j=0 := causal_mat strict j v (fun i hi=>before i hi)
  have fm := mat_zeroSpace_charZero A m model
  change mat A (v-evalNodes A P)∈zeroSpace A (m+1) at fm
  rw [map_sub] at fm
  have h : mat A v-evalNodes A (primitive P)∈zeroSpace A (m+1) := by
    have e : mat A v-evalNodes A (primitive P)=
        (mat A v-mat A (evalNodes A P))+
          (mat A (evalNodes A P)-evalNodes A (primitive P)) := by abel
    rw [e]
    exact (zeroSpace A (m+1)).add_mem fm (primitive_defect A P pd)
  have z := pure _ h
  simp only [Pi.sub_apply,evalNodes_apply,a0,zero_sub,neg_eq_zero] at z
  exact z

/-- If a weighted model differs by an ordinary weight-zero edit from
a vector supported no later than a coordinate, the coordinate's silent
backward primitive follows at the exact paid grade. The coordinate
must be an actual tree vector and its own weight must survive. -/
theorem paid_backward_primitive_zero_of_edited_support
    {s p m n : ℕ} {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K}
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder p A b) (pay : m+n+2≤p)
    {u d : Fin (s+1)→K} {P : K[X]} (pd : P.natDegree≤m)
    (model : u-evalNodes A P∈zeroSpace A m)
    {j : Fin (s+1)} (column : coordinate (K:=K) j∈treeSpace A n)
    (bj : b j≠0) (edit : ∀ i,b i*d i=0)
    (support : ∀ i,j < i → (u-d) i=0) :
    (paidBackwardPolynomial P).eval (nodes A j)=0 := by
  have direct (i : Fin (s+1)) : mat A (coordinate (K:=K) j) i=A i j := by
    change row (A i) (coordinate (K:=K) j)=A i j
    exact row_coordinate _ _
  have zero : row b (u*mat A (coordinate j))=0 := by
    simp only [row_apply,dotProduct,Pi.mul_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [direct i]
    by_cases prior : i≤j
    · rw [strict _ _ prior,mul_zero,mul_zero]
    · have gap := support i (lt_of_not_ge prior)
      change u i-d i=0 at gap
      rw [sub_eq_zero.mp gap,←mul_assoc,edit i,zero_mul]
  have read := paid_backward_coordinate_pairing ho pay pd model column
  rw [zero] at read
  exact (mul_eq_zero.mp read.symm).resolve_left bj

#print axioms paid_causal_primitive_zero
#print axioms paid_backward_primitive_zero_of_edited_support

end
end RKResearch.Certified.Graded
