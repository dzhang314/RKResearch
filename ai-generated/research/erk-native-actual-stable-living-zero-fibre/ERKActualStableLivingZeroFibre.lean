module

public import ERKActualFixedLobattoGrid
public import RKSignedPhysicalHeadPairReads
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # The physical living origin gives a singleton zero-clock fibre -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Module Reverse RKCert.Endpoint FixedLobattoDoubling
open scoped Matrix Classical

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

theorem original_strict_origin_clock_zero (strict : ∀ i j,i≤j→A i j=0) :
    nodes A (0 : Fin 18)=0 := by
  simp only [nodes,Matrix.mulVec,dotProduct,Pi.one_apply,mul_one]
  exact Finset.sum_eq_zero (fun j _=>strict 0 j (Fin.zero_le _))

structure ActualStableZeroFibre (A : Matrix (Fin 18) (Fin 18) K)
    (b : Fin 18→K) (U : Submodule K (Fin 18→K)) : Prop where
  unique : ∀ i j : Fin 18,b i≠0 → b j≠0 → nodes A i=0 → nodes A j=0 → i=j
  silentAxes : b (0:Fin 18)=0 → ∀ i : Fin 18,i≠0 → nodes A i=0 → b i=0 →
    coordinate (K:=K) i∈U

/-- A living literal origin has zero true quartic read, and so its
clock cannot be an exact physical head pair. This pays the full
reverse origin interface in the living-origin case without any
foreign marks or effective model-opening hypothesis. -/
theorem actual_stable_living_origin_zero_fibre
    (strict : ∀ i j,i≤j→A i j=0) {t : Fin 18} (grid : FixedLobattoGrid A b t)
    (originLive : b (0:Fin 18)≠0) {w : Fin 18→K} (quartic : w∈zeroSpace A 4)
    (counts : ∀ a∈physicalWeightedClocks (nodes A) b,
      (physicalLivingClockSlice (nodes A) b a).card=
        (if a∈physicalWeightedClocks (nodes A) (fun i=>b i*w i) then 2 else 1))
    (first : ∀ a,physicalClockPool (nodes A) (fun i=>b i*w i) a=0)
    (U : Submodule K (Fin 18→K)) : ActualStableZeroFibre A b U := by
  let c := nodes A
  let o : Fin 18 := 0
  let H := physicalWeightedClocks c (fun i=>b i*w i)
  have oc : c o=0 := original_strict_origin_clock_zero strict
  have seen : (0:K)∈physicalWeightedClocks c b :=
    mem_physical_weighted_clocks.mpr ⟨o,oc,originLive⟩
  have off : (0:K)∉H := by
    intro active
    have two : (physicalLivingClockSlice c b 0).card=2 := by
      rw [counts 0 seen,ite_eq_left active]
    have w0 : w o=0 := LinearMap.mem_ker.mp (origin_zeroSpace strict 4 quartic)
    exact living_quiet_row_rules_out_exact_head_pair originLive oc w0
      (first 0) two (grid.allScores 0 seen) active
  have single : (physicalLivingClockSlice c b 0).card=1 := by
    rw [counts 0 seen,ite_eq_right off]
  obtain ⟨j,single⟩ := Finset.card_eq_one.mp single
  refine ⟨?_,fun raw=>(originLive raw).elim⟩
  intro i k bi bk ci ck
  have mi := mem_physical_living_clock_slice.mpr ⟨bi,ci⟩
  have mk := mem_physical_living_clock_slice.mpr ⟨bk,ck⟩
  rw [single,Finset.mem_singleton] at mi mk
  exact mi.trans mk.symm

#print axioms actual_stable_living_origin_zero_fibre


end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
