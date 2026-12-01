module
public import ERK12WidthEighteenMinimumLiteralAffinePivot
public import ERK12WidthEighteenMinimumLiteralLateGeometry
public import ERK12RawNewtonNoLoss

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial RKCert.Endpoint ERK11PaidPrefix ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→ K}

theorem min_tail_late_active (G : MinimumLiteralLateGeometry A b) {i : Fin 6} (small : i.val< 5) :
    minTailH A b i≠0 := by
  change quadraticSeed A b (Fin.natAdd 12 i)≠0
  apply G.active
  · change 12≤ 12+i.val
    omega
  · change 12+i.val< 17
    omega

theorem min_tail_late_clocks_distinct (G : MinimumLiteralLateGeometry A b)
    {i j : Fin 6} (hi : i.val< 5) (hj : j.val< 5) (same : minTailY A i=minTailY A j) :
    i=j := by
  have lies (k : Fin 6) (kh : k.val< 5) : Fin.natAdd 12 k∈{i : Fin 18 | 12≤ i.val∧i< Fin.last 17} := by
    change 12≤ 12+k.val ∧ 12+k.val< 17
    omega
  have eq := G.distinct (lies i hi) (lies j hj) same
  apply Fin.ext
  have reads := congrArg Fin.val eq
  change 12+i.val=12+j.val at reads
  omega

/-- A literal suffix-supported original E6 input that is seen off
the terminal has nonzero fifth ordinary tap. The node/adjoint paid
data are all read from the original strict order-12 tableau. -/
theorem actual_minimum_literal_newton_top
    (strict : ∀ i j,i≤ j→ A i j=0) (ho : HasOrder 12 A b) {t : Fin 18}
    (D : MinimumAlignedDelayed A b t) (P : MinimumProtectedAligned A b t)
    (G : MinimumLiteralLateGeometry A b)
    {v : Fin 18→ K} (grade : v∈treeSpace A 6) (late : LateAt 12 v)
    (seen : ∃ i : Fin 6,i.val< 5 ∧ minTail v i≠0) :
    tap A b 5 v≠0 := by
  have ht : minTailH A b 5=0 := P.terminalH
  have yt : minTailY A 5=0 := P.terminal
  have pB : minTail b 4≠0 := P.penLive
  have pY : minTailY A 4≠0 := P.penOffUnit
  have pH : minTailH A b 4=-(minTail b 4*(minTailY A 4)^2) := P.penH
  have endB : minTail b 5≠0 := P.lastLive
  have edge : minTailMatrix A 5 4≠0 := by
    change A (Fin.last 17) penultimate18≠0
    have paid := P.betaPen
    rw [mat_transpose_penultimate strict] at paid
    exact (mul_ne_zero_iff.mp paid).1
  have active (i : Fin 6) (small : i.val< 5) := min_tail_late_active G small
  have distinct (i j : Fin 6) (hi : i.val< 5) (hj : j.val< 5) (same : minTailY A i=minTailY A j) :=
    min_tail_late_clocks_distinct G hi hj same
  have diff : minTailY A 3≠minTailY A 4 :=
    fun eq=>(by decide : (3:Fin 6)≠4) (distinct 3 4 (by decide) (by decide) eq)
  obtain ⟨L,degree,live,law,root⟩ := actual_minimum_literal_affine_pivot strict ho D P (active 3 (by decide)) diff
  obtain ⟨hPaid,bPaid⟩ := actual_minimum_literal_newton_moments strict ho D grade late
  have nonzero := raw_distinct_newton_top_visible (A:=minTailMatrix A)
    (b:=minTail b) (y:=minTailY A) (h:=minTailH A b) (v:=minTail v)
    (literal_six_matrix_strict strict) active distinct ht yt pB pY pH endB edge
    (actual_minimum_literal_quadratic_adjoint strict D P)
    L degree live law root seen hPaid bPaid
  rwa [literal_six_raw_tap strict late 5] at nonzero

#print axioms actual_minimum_literal_newton_top

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
