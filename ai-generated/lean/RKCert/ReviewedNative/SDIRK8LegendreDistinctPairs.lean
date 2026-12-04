module

public import RKCert.ReviewedNative.SDIRK8OriginalLegendreDefectFactor
public import RKCert.ReviewedNative.SDIRK8ActualUniqueSink
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Legendre
open RKResearch FiniteRootedTree Module
open scoped BigOperators Matrix

variable {K : Type*} [Field K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}

/-- Both grade parities are tight at ten stages. We only need the two
base ranks and the five packets through grade six. -/
private theorem exact_eight_packets
    (o : HasOrder 8 A b) (w : s ≤ 10) (lo : A.IsLowerTriangular)
    (nz : ∀ i, A i i ≠ 0) :
    finrank K (treeSpace A 0) = 1 ∧ finrank K (treeSpace A 1) = 2 ∧
      ExactVolterraPacket A 0 2 ∧ ExactVolterraPacket A 1 3 ∧
      ExactVolterraPacket A 2 3 ∧ ExactVolterraPacket A 3 2 ∧ ExactVolterraPacket A 4 1 := by
  have e0 := nonsingular_rank_step o lo nz 0 2 (by decide) (by decide)
  have e1 := nonsingular_rank_step o lo nz 1 3 (by decide) (by decide)
  have e2 := nonsingular_rank_step o lo nz 2 3 (by decide) (by decide)
  have e3 := nonsingular_rank_step o lo nz 3 2 (by decide) (by decide)
  have e4 := nonsingular_rank_step o lo nz 4 1 (by decide) (by decide)
  have e5 := nonsingular_rank_step o lo nz 5 0 (by decide) (by decide)
  change 3 + finrank K (treeSpace A 0) ≤ finrank K (treeSpace A 2) at e0
  change 4 + finrank K (treeSpace A 1) ≤ finrank K (treeSpace A 3) at e1
  change 4 + finrank K (treeSpace A 2) ≤ finrank K (treeSpace A 4) at e2
  change 3 + finrank K (treeSpace A 3) ≤ finrank K (treeSpace A 5) at e3
  change 2 + finrank K (treeSpace A 4) ≤ finrank K (treeSpace A 6) at e4
  change 1 + finrank K (treeSpace A 5) ≤ finrank K (treeSpace A 7) at e5
  have b0 : 1 ≤ finrank K (treeSpace A 0) := parityCensus_le_finrank o lo nz 0 (by decide)
  have b1 : 2 ≤ finrank K (treeSpace A 1) := parityCensus_le_finrank o lo nz 1 (by decide)
  have cap (j : ℕ) : finrank K (treeSpace A j) ≤ s := by
    simpa only [Module.finrank_fin_fun] using Submodule.finrank_le (treeSpace A j)
  have h6 := cap 6
  have h7 := cap 7
  exact ⟨by omega, by omega,
    exact_volterra_packet o lo nz (by decide) (by decide) (by
      change finrank K (treeSpace A 2) = 3 + finrank K (treeSpace A 0)
      omega),
    exact_volterra_packet o lo nz (by decide) (by decide) (by
      change finrank K (treeSpace A 3) = 4 + finrank K (treeSpace A 1)
      omega),
    exact_volterra_packet o lo nz (by decide) (by decide) (by
      change finrank K (treeSpace A 4) = 4 + finrank K (treeSpace A 2)
      omega),
    exact_volterra_packet o lo nz (by decide) (by decide) (by
      change finrank K (treeSpace A 5) = 3 + finrank K (treeSpace A 3)
      omega),
    exact_volterra_packet o lo nz (by decide) (by decide) (by
      change finrank K (treeSpace A 6) = 2 + finrank K (treeSpace A 4)
      omega)⟩

/-- A nowhere-zero quadratic defect gives the same image as the
invertible Volterra map in every tight packet. -/
private theorem defect_image_of_packet (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (nz : ∀ i, A i i ≠ 0) {d : Fin s → K} (pure : d ∈ zeroSpace A 2) (live : ∀ i, d i ≠ 0)
    {j q : ℕ} (paid : j + 1 ≤ 8) (packet : ExactVolterraPacket A j q) :
    (treeSpace A j).map (diag d) = zeroSpace A (j+2) := by
  have inc : (treeSpace A j).map (diag d) ≤ zeroSpace A (j+2) := by
    rintro _ ⟨v, hv, rfl⟩
    rw [show diag d v = d * v from funext fun i => diag_apply d v i]
    simpa only [Nat.add_comm] using zeroSpace_mul_treeSpace o paid pure hv
  let e : (Fin s → K) ≃ₗ[K] (Fin s → K) :=
    LinearEquiv.ofBijective (volterra A)
      ⟨volterra_injective lo nz, LinearMap.surjective_of_injective (volterra_injective lo nz)⟩
  let f : (Fin s → K) ≃ₗ[K] (Fin s → K) :=
    LinearEquiv.ofBijective (diag d)
      ⟨mul_injective_on_stages live, LinearMap.surjective_of_injective (mul_injective_on_stages live)⟩
  apply Submodule.eq_of_le_of_finrank_eq inc
  rw [packet.defect, show finrank K ((treeSpace A j).map (volterra A)) =
      finrank K (treeSpace A j) from e.finrank_map_eq _]
  exact f.finrank_map_eq _

private theorem zero_of_base_rank (o : HasOrder 8 A b) {q : ℕ} (pay : 2*q+1 ≤ 8)
    (rank : finrank K (treeSpace A q) = q+1) : zeroSpace A q = ⊥ := by
  have hr := treeSpace_rank_eq_of_separation o (q:=q) (by omega) (coeff_separated o pay)
  exact Submodule.finrank_eq_zero.mp (by omega)

private theorem clock_columns_equal {i k : Fin s} (same : nodes A i = nodes A k)
    (j : ℕ) (a : Fin (j+1) → K) : coeffEval A j a i = coeffEval A j a k := by
  simp only [coeffEval_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, normTree_clockTree, same]

/-- Equal clock and quadratic defect would identify the evaluations of
the entire grade-six tree space, which is all stage columns. This holds
for a nonzero diagonal without assuming it is constant. -/
theorem clock_defect_pairs_injective (o : HasOrder 8 A b) (w : s ≤ 10) (lo : A.IsLowerTriangular)
    (nz : ∀ i, A i i ≠ 0) {d : Fin s → K} (pure : d ∈ zeroSpace A 2) (live : ∀ i, d i ≠ 0) :
    Function.Injective (fun i : Fin s => (nodes A i, d i)) := by
  classical
  intro i k same
  have hc := congrArg Prod.fst same
  have hd := congrArg Prod.snd same
  change nodes A i = nodes A k at hc
  change d i = d k at hd
  obtain ⟨r0, _, p0, _, p2, _, p4⟩ := exact_eight_packets o w lo nz
  have base (v : Fin s → K) (hv : v ∈ treeSpace A 0) : v i = v k := by
    rw [treeSpace_coeff_sup o (by decide : 0+1≤8),
      zero_of_base_rank o (by decide) r0, sup_bot_eq] at hv
    obtain ⟨a,rfl⟩ := hv
    exact clock_columns_equal hc _ a
  have advance {j q : ℕ} (paid : j + 1 ≤ 8) (packet : ExactVolterraPacket A j q)
      (h : ∀ v : Fin s → K, v ∈ treeSpace A j → v i = v k)
      (v : Fin s → K) (hv : v ∈ treeSpace A (j+2)) : v i = v k := by
    rw [packet.split, ← packet.defect, ← defect_image_of_packet o lo nz pure live paid packet] at hv
    obtain ⟨c,⟨a,rfl⟩,z,⟨u,hu,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hv
    simp only [Pi.add_apply, diag_apply, clock_columns_equal hc q a, hd, h u hu]
  have r2 := advance (by decide) p0 base
  have r4 := advance (by decide) p2 r2
  have r6 := advance (by decide) p4 r4
  by_contra diff
  have hv : (Pi.single i (1:K) : Fin s → K) ∈ treeSpace A 6 := by
    rw [(RearRead.six_top_and_tight o w lo nz).1]
    exact Submodule.mem_top
  have impossible := r6 _ hv
  simp [Ne.symm diff] at impossible

section CubicTrace
variable [CharZero K]

def cubicTrace (x : K) := 20*x^3-30*x^2+12*x-1

/-- The second defining equation of the physical pairs: its scalar
trace is the shifted Legendre cubic, and its total weighted grade is
at most five. The variable d has grade two. -/
theorem cubic_trace_factor (o : HasOrder 8 A b) (w : s ≤ 10) (lo : A.IsLowerTriangular)
    (nz : ∀ i, A i i ≠ 0) {d : Fin s → K} (pure : d ∈ zeroSpace A 2) (live : ∀ i, d i ≠ 0) :
    ∃ a : Fin 4 → K, ∃ f : Fin 2 → K, ∀ i,
      cubicTrace (nodes A i) = d i * (coeffEval A 3 a i + d i * coeffEval A 1 f i) := by
  obtain ⟨_,r1,_,p1,_,p3,_⟩ := exact_eight_packets o w lo nz
  let L : Fin 4 → K := ![-1,12,-30,20]
  have l (i : Fin s) : coeffEval A 3 L i = cubicTrace (nodes A i) := by
    simp only [coeffEval_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, normTree_clockTree]
    norm_num [L, cubicTrace, Fin.sum_univ_succ]
    ring
  have hL : coeffEval A 3 L ∈ treeSpace A 5 :=
    treeSpace_mono A (by decide) (coeffEval_mem_treeSpace A 3 L)
  have hp := p3.zero_of_paid_probes o (by decide) (by decide) hL
      (fun k => by
        rw [probe_coeffEval o (by have hk := k.isLt; omega)]
        fin_cases k <;> norm_num [L, Fin.sum_univ_succ])
  rw [← defect_image_of_packet o lo nz pure live (by decide) p3] at hp
  obtain ⟨v,hv,hv_eq⟩ := hp
  rw [p1.split, ← p1.defect, ← defect_image_of_packet o lo nz pure live (by decide) p1,
    treeSpace_coeff_sup o (by decide : 1+1≤8), zero_of_base_rank o (by decide) r1, sup_bot_eq] at hv
  obtain ⟨x,⟨a,rfl⟩,y,⟨z,⟨f,rfl⟩,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hv
  refine ⟨a,f,fun i => ?_⟩
  have hh := congrFun hv_eq i
  rw [l] at hh
  simpa only [diag_apply, Pi.add_apply] using hh.symm

end CubicTrace
end RKResearch.Certified.Graded.DepthNine.Legendre
