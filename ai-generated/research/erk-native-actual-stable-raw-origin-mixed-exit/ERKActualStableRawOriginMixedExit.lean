module

public import ERKActualLobattoMixedPools
public import RKAnchoredRawAxisDebit
public import RKSignedMixedRawWitness
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # Original raw origin exit via the paid companion, not reverse repeats -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Module Reverse FixedLobattoDoubling
open scoped Matrix Classical

noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- For a raw original physical origin, two paid nonzero nonmodel
raw clock fibres and five exact weighted head pairs contradict the
actual grade-eight companion pairing. The aggregate companion
forces a genuine additional raw axis on a model/zero clock.
No assumption on the number of loud forward models or on the
chronology of repeated zero clocks is used. -/
theorem actual_raw_origin_contradiction_of_paid_mixed_companion
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b)
    (bo : b (0:Fin 18)=0)
    {U : Submodule K (Fin 18→K)} (stable : U.map (diag (nodes A))≤U)
    (pure : U≤zeroSpace A 4) (raw : U≤(diag b).ker)
    (budget : finrank K (diag b).ker≤finrank K U+3)
    {w h g : Fin 18→K} (quartic : w∈zeroSpace A 4)
    (g8 : g∈annih (treeSpace A 8))
    (α : K) (coeff : K→K)
    (split : ∀ i,b i*w i=α*h i+coeff (reflectedClock A i)*g i)
    (zeroH : ∀ a,physicalClockPool (reflectedClock A) (fun i=>h i*w i) a=0)
    (five : (physicalWeightedClocks (reflectedClock A) (fun i=>b i*w i)).card=5)
    (second : ∀ a∈physicalWeightedClocks (reflectedClock A) (fun i=>b i*w i),
      physicalClockPool (reflectedClock A) (fun i=>b i*w i^2) a≠0)
    {t : Fin 18} (live : b t≠0) (axis : coordinate (K:=K) t∈treeSpace A 6)
    {u : Fin 18→K} (uU : u∈U)
    (marker : ∀ i,nodes A i*interiorQuintic (nodes A i)=coordinate (K:=K) t i+u i)
    (P : Finset K) (two : P.card=2)
    (foreign : ∀ a∈P,a≠0 ∧ interiorQuintic a≠0)
    (v : P→Fin 18→K) (vRaw : ∀ a,v a∈(diag b).ker) (vLoud : ∀ a,v a∉U)
    (vLocal : ∀ (a : P) (i : Fin 18),nodes A i≠(a:K) → v a i=0) : False := by
  let o : Fin 18 := 0
  let c := nodes A
  have gc (k : ℕ) (hk : k<5) : (∑ i : Fin 18,(g i*w i)*(reflectedClock A i)^k)=0 :=
    actual_quartic_mixed_moments_of_annihilator g8 quartic k (by omega)
  obtain ⟨i,bi,z,score,_⟩ := raw_mixed_read_outside_weighted_head
    (reflectedClock A) b w h g α coeff split zeroH 5 (by decide) five second gc
  have magic := actual_lobatto_mixed_annihilator_pool_is_root ho stable pure quartic
    g8 live axis uU marker (reflectedClock A i) score
  rw [reflected_mixed_eval] at magic
  change ((1-c i)-1)*interiorQuintic (1-c i)=0 at magic
  rw [interiorQuintic_reflect] at magic
  have root : c i=0 ∨ interiorQuintic (c i)=0 := by
    rcases mul_eq_zero.mp magic with zero|zero
    · exact Or.inl (by linear_combination -zero)
    · exact Or.inr (neg_eq_zero.mp zero)
  have origin : c o=0 := by
    change (∑ j : Fin 18,A o j * (1:K))=0
    apply Finset.sum_eq_zero
    intro j _
    rw [strict o j (Fin.zero_le j),zero_mul]
  have fresh : c o∉P := fun inP=>(foreign _ inP).1 origin
  have query : c i∉P := fun inP=>root.elim (foreign _ inP).1 (foreign _ inP).2
  have w0 : w o=0 := LinearMap.mem_ker.mp (origin_zeroSpace strict 4 quartic)
  have io : i≠o := by
    intro same
    subst i
    exact z (by rw [w0,mul_zero])
  have anchor (x : Fin 18→K) (xU : x∈U) : x o=0 :=
    LinearMap.mem_ker.mp (origin_zeroSpace strict 4 (pure xU))
  have ei := other_anchored_raw_axis_mem_of_two_blocks b c U o bo anchor raw stable budget
    P two fresh v vRaw vLoud vLocal io query bi
  have sameAxis : coordinate (K:=K) i=(Pi.single i (1:K):Fin 18→K) := by
    ext j
    by_cases same : j=i
    · subst j
      simp [coordinate]
    · simp [coordinate,Pi.single_apply,same,Ne.symm same]
  rw [←sameAxis] at ei
  have vanished := mem_annih.mp g8 _
    (treeSpace_mono A (by decide : 4≤8) (zeroSpace_le_treeSpace A 4 (pure ei)))
  rw [row_coordinate] at vanished
  exact z (by rw [vanished,zero_mul])

#print axioms actual_raw_origin_contradiction_of_paid_mixed_companion

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
