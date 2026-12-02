module

public import ERK12WidthEighteenMinimumInvariantAnnihilator
public import ERK12WidthEighteenMinimumResidualRawStrata

import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # Original living clock fibres in a delayed length-two chart -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open ERK11PaidPrefix
open scoped Matrix Classical BigOperators

noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- A true numerical E6 vector restricts to an affine function of
the head amplitudes along one fixed living abscissa. -/
theorem actual_minimum_delayed_living_fibre_affine
    (ho : HasOrder 12 A b) {U : Submodule K (Fin 18 → K)}
    {w : Fin 18 → K} (H : MinimumLiveHead A 2 U w) (raw : U ≤ ghostSpace b)
    (a : K) {v : Fin 18 → K} (grade : v ∈ treeSpace A 6) :
    ∃ d e : K, ∀ i, b i ≠ 0 → nodes A i = a → v i = d + e*w i := by
  rw [treeSpace_coeff_sup ho (q:=6) (by decide)] at grade
  obtain ⟨_,⟨s,rfl⟩,g,hg,rfl⟩ := Submodule.mem_sup.mp grade
  rw [H.six] at hg
  obtain ⟨u,uU,P,_,rfl⟩ := HeadFiber.exists_poly hg
  refine ⟨∑ j : Fin 7,s j*a^(j:ℕ),P.eval a,?_⟩
  intro i live ci
  have ui := (mul_eq_zero.mp (mem_ghostSpace.mp (raw uU) i)).resolve_left live
  simp only [Pi.add_apply,coeffEval_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,normTree_clockTree,ci,ui,weightedEval_apply,zero_add]

/-- A full original E6 annihilator row supported at just one
nonunit clock must vanish, whether or not its physical support is
living. The key step is its genuine zero physical terminal read. -/
theorem actual_minimum_delayed_nonunit_localized_dual_zero
    {t : Fin 18} (D : MinimumAlignedDelayed A b t) {a : K} (a1 : a ≠ 1)
    {z : Fin 18 → K} (dual : z ∈ annih (treeSpace A 6))
    (support : ∀ i, nodes A i ≠ a → z i = 0) : z=0 := by
  have t0 : z t=0 := support t (fun e=>a1 (e.symm.trans D.terminalUnit))
  have inB : z∈back A b 4 := by
    rw [D.measured.backFull]
    exact mem_zeroAt.mpr ⟨dual,t0⟩
  rw [D.hBand 4 (by decide)] at inB
  apply weightedBand_single_clock_eq_zero D.hSites inB (a:=(1:K)-a)
  intro i off
  apply support i
  intro e
  apply off
  change (1:K)-nodes A i=1-a
  rw [e]

/-- At a nonunit living clock, the actual head amplitude is a
physically injective coordinate among the living rows. -/
theorem actual_minimum_delayed_nonunit_living_amplitude_inj
    (ho : HasOrder 12 A b) {t : Fin 18} (D : MinimumAlignedDelayed A b t)
    {U : Submodule K (Fin 18 → K)} {w : Fin 18 → K}
    (H : MinimumLiveHead A 2 U w) (raw : U ≤ ghostSpace b)
    {a : K} (a1 : a ≠ 1) {i j : Fin 18} (bi : b i ≠ 0) (bj : b j ≠ 0)
    (ci : nodes A i=a) (cj : nodes A j=a) (same : w i=w j) : i=j := by
  by_contra ij
  let z := coordinate (K:=K) i-coordinate j
  have zd : z∈annih (treeSpace A 6) := by
    apply mem_annih.mpr
    intro v grade
    obtain ⟨g,h,profile⟩ := actual_minimum_delayed_living_fibre_affine ho H raw a grade
    change row (coordinate i-coordinate j) v=0
    rw [row_apply,dotProduct_comm,←row_apply,map_sub,row_coordinate,row_coordinate,
      profile i bi ci,profile j bj cj,same,sub_self]
  have loc (k : Fin 18) (off : nodes A k≠a) : z k=0 := by
    have ni : k≠i := fun e=>off (e.symm ▸ ci)
    have nj : k≠j := fun e=>off (e.symm ▸ cj)
    simp [z,coordinate,ni,nj]
  have zero := congrFun (actual_minimum_delayed_nonunit_localized_dual_zero D a1 zd loc) i
  simp [z,coordinate,ij] at zero

/-- Two identified distinct living sites exhaust a nonunit fibre
of a delayed length-two chart: a third would give a nonzero
rank-two dual supported on that single clock. -/
theorem actual_minimum_delayed_nonunit_living_two_exhaust
    (ho : HasOrder 12 A b) {t : Fin 18} (D : MinimumAlignedDelayed A b t)
    {U : Submodule K (Fin 18 → K)} {w : Fin 18 → K}
    (H : MinimumLiveHead A 2 U w) (raw : U ≤ ghostSpace b)
    {a : K} (a1 : a ≠ 1) {i j : Fin 18} (ij : i≠j)
    (bi : b i≠0) (bj : b j≠0) (ci : nodes A i=a) (cj : nodes A j=a) :
    ∀ k, b k≠0 → nodes A k=a → k=i ∨ k=j := by
  intro k bk ck
  by_contra! neither
  obtain ⟨ki,kj⟩ := neither
  have wi : w i≠w j := fun eq=>ij
    (actual_minimum_delayed_nonunit_living_amplitude_inj ho D H raw a1 bi bj ci cj eq)
  let z := (w j-w k)•coordinate (K:=K) i+
    (w k-w i)•coordinate j+(w i-w j)•coordinate k
  have zd : z∈annih (treeSpace A 6) := by
    apply mem_annih.mpr
    intro v grade
    obtain ⟨g,h,profile⟩ := actual_minimum_delayed_living_fibre_affine ho H raw a grade
    change row z v=0
    rw [row_apply,dotProduct_comm,←row_apply]
    simp only [z,map_add,map_smul,smul_eq_mul,row_coordinate,
      profile i bi ci,profile j bj cj,profile k bk ck]
    ring
  have loc (l : Fin 18) (off : nodes A l≠a) : z l=0 := by
    have ni : l≠i := fun e=>off (e.symm ▸ ci)
    have nj : l≠j := fun e=>off (e.symm ▸ cj)
    have nk : l≠k := fun e=>off (e.symm ▸ ck)
    simp [z,coordinate,ni,nj,nk]
  have zero := congrFun (actual_minimum_delayed_nonunit_localized_dual_zero D a1 zd loc) k
  have bad : w i-w j=0 := by simpa [z,coordinate,ki,kj] using zero
  exact wi (sub_eq_zero.mp bad)

#print axioms actual_minimum_delayed_living_fibre_affine
#print axioms actual_minimum_delayed_nonunit_localized_dual_zero
#print axioms actual_minimum_delayed_nonunit_living_amplitude_inj
#print axioms actual_minimum_delayed_nonunit_living_two_exhaust

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
