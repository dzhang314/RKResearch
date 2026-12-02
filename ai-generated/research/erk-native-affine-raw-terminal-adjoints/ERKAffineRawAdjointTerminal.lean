module

public import ERK12WidthEighteenAffineAdjointReads
public import ERK12WidthEighteenAffineUnrepairedKernel
public import ERKLastTwoPairTripleAdjoint
public import ERKThreeAdjointPenultimate

@[expose] public section

/-! # Raw three reflected rows and literal terminal tests before a binary fit -/
namespace RKResearch.Certified.Graded.Reverse
open RKResearch
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K]

theorem affineCoordinateMix_factor_one {n : ℕ} {a d : Fin n} (u : Fin n→K) :
    affineCoordinateMix a d (1:K) u=u := by
  funext k
  by_cases kd : k=d
  · subst k
    rw [affineCoordinateMix_at,one_mul]
    ring
  · exact affineCoordinateMix_off a d 1 u kd

/-- Identity affine coordinate factor leaves the original strict
matrix itself unchanged, not only its paid evaluated profiles. -/
theorem affineConjugate_factor_one {n : ℕ} {a d : Fin n} (ad : a≠d)
    (A : Matrix (Fin n) (Fin n) K) : affineConjugate A a d (1:K)=A := by
  funext i j
  have f := affineConjugate_intertwines (A:=A) ad (one_ne_zero : (1:K)≠0) (coordinate (K:=K) j)
  simp only [affineCoordinateMix_factor_one] at f
  have g := congrFun f i
  change row (affineConjugate A a d (1:K) i) (coordinate j)=row (A i) (coordinate j) at g
  simpa only [row_coordinate] using g

theorem affineConjugateWeights_factor_one {n : ℕ} {a d : Fin n} (ad : a≠d)
    (w : Fin n→K) : affineConjugateWeights a d (1:K) w=w := by
  funext i
  have q := affineConjugateWeights_dual ad (one_ne_zero : (1:K)≠0) w (coordinate (K:=K) i)
  simpa only [affineCoordinateMix_factor_one,row_coordinate] using q

/-- Exact last-coordinate evaluation of a reflected row in a
physically strict tableau. -/
theorem strict_reflected_row_at_last {n : ℕ} {B : Matrix (Fin (n+1)) (Fin (n+1)) K}
    {w : Fin (n+1)→K} (st : ∀ i j,i≤j → B i j=0) (k : ℕ) :
    reflectedStageRow B w k (Fin.last n)=-w (Fin.last n)*(reflectedClock B (Fin.last n))^(k+1) := by
  have tail (i : Fin (n+1)) (e : Fin.last n < i) : reflectedStageWeight B w k i=0 :=
    False.elim (not_lt_of_ge (Fin.le_last i) e)
  have zero : (Bᵀ*ᵥreflectedStageWeight B w k) (Fin.last n)=0 :=
    transpose_tail_zero st tail le_rfl
  simp only [reflectedStageRow,Pi.sub_apply,Pi.smul_apply,zero,smul_zero,zero_sub,reflectedStageWeight,neg_mul]

/-- At the first two retained reverse slots one paid one-row kernel
and three adjoint measurements suffice; no nonunary repair or next
ordinary order hypothesis is used. -/
theorem strict_three_raw_terminal_tests {n : ℕ} {B : Matrix (Fin (n+2)) (Fin (n+2)) K}
    {w η : Fin (n+2)→K} {κ : K}
    (strict : ∀ i j,i≤j → B i j=0) (kn : κ≠0)
    (first : firstSeed B w=(-κ) • η)
    (paid : ∀ k≤2, ∀ u, row η u=0 → row (reflectedStageRow B w k) u=0) :
    let j := pairLast n
    let i := pairPenult n
    let y := reflectedClock B j
    let z := reflectedClock B i
    κ*η j=w j*y ∧
      (w j≠0 → y≠0 → B j i=0 ∧ (w i*z=0 ∨ z=y) ∧
        (w i*z=0 → η i=0) ∧ κ*η i=w i*z) := by
  let j := pairLast n
  let i := pairPenult n
  let y := reflectedClock B j
  let z := reflectedClock B i
  have hlast : κ*η j=w j*y := by
    have e := congrFun first j
    change reflectedStageRow B w 0 (Fin.last (n+1))=(-κ)*η j at e
    rw [strict_reflected_row_at_last strict,show 0+1=1 by decide,pow_one] at e
    linear_combination e
  refine ⟨hlast,?_⟩
  intro live off
  have ηj : η j≠0 := by
    intro ez
    rw [ez,mul_zero] at hlast
    exact (mul_ne_zero live off) hlast.symm
  have lines (k : ℕ) (k2 : k≤2) : reflectedStageRow B w k=(-(κ*y^k)) • η := by
    have e := exact_row_on_one_kernel (reflectedStageRow B w k) η j ηj
      (fun u h=>paid k k2 u h)
    have endRead : reflectedStageRow B w k j=-w j*y^(k+1) := strict_reflected_row_at_last strict k
    have eq : (-w j*y^(k+1))/η j=-(κ*y^k) := by
      apply (div_eq_iff ηj).mpr
      rw [pow_succ]
      linear_combination y^k*hlast
    rw [e,endRead,eq]
  have tap (v : Fin (n+2) → K) : (Bᵀ*ᵥv) i=B j i*v j := by
    change (∑ r : Fin (n+2),B r i*v r)=B j i*v j
    apply Finset.sum_eq_single j
    · intro r _ diff
      have early : r ≤ i := by
        change r.val≤n
        have h := r.isLt
        have e : r.val≠n+1 := fun v=>diff (Fin.ext v)
        omega
      rw [strict r i early,zero_mul]
    · simp
  have eq (k : ℕ) (hk : k≤2) :
      ((k+1:ℕ):K)*w j*y^k*B j i=w i*z^(k+1)-κ*y^k*η i := by
    have q := congrFun (lines k hk) i
    simp only [reflectedStageRow,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,tap,reflectedStageWeight] at q
    change ((k+1:ℕ):K)*(B j i*(w j*y^k))-w i*z^(k+1)=(-(κ*y^k))*η i at q
    linear_combination q
  have h0 : w j*B j i=w i*z-κ*η i := by simpa using eq 0 (by decide)
  have h1 : 2*w j*y*B j i=w i*z^2-κ*y*η i := by simpa using eq 1 (by decide)
  have h2 : 3*w j*y^2*B j i=w i*z^3-κ*y^2*η i := by simpa using eq 2 (by decide)
  obtain ⟨zero,alt,rawEta⟩ := three_collinear_adjoints_penultimate live off kn h0 h1 h2
  have read : κ*η i=w i*z := by rw [zero,mul_zero] at h0; linear_combination h0
  exact ⟨zero,alt,rawEta,read⟩

#print axioms affineConjugate_factor_one
#print axioms affineConjugateWeights_factor_one
#print axioms strict_reflected_row_at_last
#print axioms strict_three_raw_terminal_tests

end
end RKResearch.Certified.Graded.Reverse

namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- The unedited literal prefix has all three true paid adjoints on
the raw discrepancy kernel. This is the affine adjoint transfer at
the identity coordinate change, not an ordinary order-eleven claim. -/
theorem actual_width_eighteen_affine_raw_adjoint_rows
    (floor : OrdinaryElevenNoWidthSixteen K)
    (strict : ∀ i j, i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (no : ¬AlignedOrdinaryTwelveWidthEighteen K)
    {a d : Fin 16} (ad : a≠d) (θ : K) (choice : Fin 16⊕K)
    (same : nodes A (pairIn a)=nodes A (pairIn d))
    (graph : ∀ v∈treeSpace A 9,
      linearTailCopy (affineReadbackRow a d θ) (affineTailTerminalReadback a d choice)
        (prefixRestrict (pairPrefixBound 16) v)=v)
    (kernel : AffineUnrepairedKernel A (affineReadbackRow a d θ) (affineTailTerminalReadback a d choice)) :
    let P := affineReadbackRow a d θ
    let T := affineTailTerminalReadback a d choice
    let B := prefixMatrix A (pairPrefixBound 16)
    let w := linearTailFold P T b
    let η := linearTailPenultAdvance A P
    firstSeed B w=(-linearTailDiscrepancyCoefficient A b) • η ∧
      ∀ k≤2, ∀ u, row η u=0 → row (reflectedStageRow B w k) u=0 := by
  have h := actual_width_eighteen_affine_adjoint_reads floor strict ho f6 no ad θ choice same graph
    (one_ne_zero : (1:K)≠0)
  dsimp only at h ⊢
  simp only [affineConjugate_factor_one ad,affineConjugateWeights_factor_one ad,affineCoordinateMix_factor_one] at h
  refine ⟨h.1,?_⟩
  intro k hk u hu
  have f := h.2 k hk _ ((kernel.graphEight u).mp hu)
  rw [prefix_restrict_linearTailCopy] at f
  exact f

#print axioms actual_width_eighteen_affine_raw_adjoint_rows

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
