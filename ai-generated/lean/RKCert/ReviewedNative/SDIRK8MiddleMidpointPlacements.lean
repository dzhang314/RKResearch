module

public import RKCert.ReviewedNative.SDIRK8ActualPairReflection
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Accelerator
open RKResearch Graded CubicReads RearRead Interpolation

/-- Chronological order: ordinary fourth, ordinary fifth,
signed fifth, signed fourth. A signed clock is still stored here in
the original physical coordinate. -/
def middleSlot : Fin 4→Fin 10 := ![3,4,5,6]
def middleEmbedding : Fin 4 ↪ Fin 10 := ⟨middleSlot,by decide⟩
def middleSlots : Finset (Fin 10) := Finset.univ.map middleEmbedding

def outerOpening (j : Fin 3) : Fin 10 := ⟨j.val,by omega⟩

private theorem outside_opening : ∀ i : Fin 10, i∉middleSlots →
    ∃ j : Fin 3, i=outerOpening j ∨ i=Frame.back (outerOpening j) := by decide

private theorem middle_back : ∀ i : Fin 10,Frame.back i∈middleSlots ↔ i∈middleSlots := by decide

/-- Exactly the six ways to choose two of the four middle sites. -/
theorem midpoint_choices (M : Finset (Fin 4)) (h : M.card=2) :
    M={0,1} ∨ M={0,2} ∨ M={0,3} ∨ M={1,2} ∨ M={1,3} ∨ M={2,3} := by
  have all : ∀ M : Finset (Fin 4),M.card=2 →
      M={0,1} ∨ M={0,2} ∨ M={0,3} ∨ M={1,2} ∨ M={1,3} ∨ M={2,3} := by decide
  exact all M h

variable {K : Type*} [Field K] [CharZero K]

/-- Once the outer six pairs reflect within themselves, the two
nonmidpoint pairs among the middle four must reflect each other. -/
theorem two_remaining_middle_reflect (c z : Fin 10→K)
    (inj : Function.Injective (fun i=>(c i,z i)))
    (reflect : ∀i,∃j,c i+c j=1 ∧ z i=z j)
    (outer : ∀i,i∉middleSlots → c i+c (Frame.back i)=1 ∧ z i=z (Frame.back i))
    (i j : Fin 4) (ni : c (middleSlot i)≠1/2)
    (rest : ∀ k : Fin 4, k≠i → k≠j → c (middleSlot k)=1/2) :
    c (middleSlot i)+c (middleSlot j)=1 ∧ z (middleSlot i)=z (middleSlot j) := by
  obtain ⟨partner,hc,hz⟩ := reflect (middleSlot i)
  have iMem : middleSlot i∈middleSlots := Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have inside : partner∈middleSlots := by
    by_contra out
    obtain ⟨cc,zz⟩ := outer partner out
    have ct : c (middleSlot i)=c (Frame.back partner) := by linear_combination hc-cc
    have eq := inj (Prod.ext ct (hz.trans zz))
    rw [eq] at iMem
    exact out ((middle_back partner).mp iMem)
  obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp inside
  change c (middleSlot i)+c (middleSlot k)=1 at hc
  change z (middleSlot i)=z (middleSlot k) at hz
  have ki : k≠i := by
    intro h
    rw [h] at hc
    apply ni
    linear_combination (1/2:K)*hc
  have kj : k=j := by
    by_contra no
    have mk := rest k ki no
    apply ni
    linear_combination hc-mk
  subst k
  exact ⟨hc,hz⟩

variable {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

structure MidpointDeck (c z : Fin 10→K) (M : Finset (Fin 4)) : Prop where
  count : M.card=2
  atMid : ∀i : Fin 4,i∈M ↔ c (middleSlot i)=1/2
  notOuterMid : ∀i,i∉middleSlots → c i≠1/2
  injective : Function.Injective (fun i=>(c i,z i))
  reflected : ∀i,∃j,c i+c j=1 ∧ z i=z j
  outerReflected : ∀i,i∉middleSlots → c i+c (Frame.back i)=1 ∧ z i=z (Frame.back i)

theorem actual_midpoint_deck (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (dirty : ∀i,monomialStageDefect A 1 i≠0) (same : F.t=F.u)
    (unit : ∀i,b i*D2 A i=signedSecond A b i) :
    ∃ M : Finset (Fin 4), MidpointDeck (fun i=>nodes A (F.spine.node i))
      (fun i=>normalizedDefect A g (F.spine.node i)) M := by
  classical
  let c (i : Fin 10) := nodes A (F.spine.node i)
  let z (i : Fin 10) := normalizedDefect A g (F.spine.node i)
  let E : Fin 10 ↪ Fin s := ⟨F.spine.node,F.spine.node.injective⟩
  let M := Finset.univ.filter (fun i : Fin 4 => c (middleSlot i)=1/2)
  let outer := (Finset.univ \ middleSlots).map E
  have six : 6≤outer.card := by rw [Finset.card_map]; decide
  obtain ⟨two,notMid⟩ := actual_midpoints_equal_shift_scale_one F o lo ng hd dirty same unit
  have sample := reflected_opening_sites_of_unit_scale F o lo ng hd (dirty _) same unit
  have outerClock (i) (h : i∉middleSlots) : c i≠1/2 := by
    obtain ⟨j,rfl|rfl⟩ := outside_opening i h
    · exact (notMid j).1
    · exact (notMid j).2
  have outerReflect (i) (h : i∉middleSlots) :
      c i+c (Frame.back i)=1 ∧ z i=z (Frame.back i) := by
    obtain ⟨j,rfl|rfl⟩ := outside_opening i h
    · exact sample j
    · rw [Frame.back_back]
      exact ⟨(add_comm _ _).trans (sample j).1,(sample j).2.symm⟩
  have sampleReflect (i) (hi : i∈outer) : ∃ j,
      nodes A i+nodes A j=1 ∧ normalizedDefect A g i=normalizedDefect A g j := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hi
    have v := outerReflect p (Finset.mem_sdiff.mp hp).2
    exact ⟨F.spine.node (Frame.back p),v⟩
  have off : ∃ i∈outer,nodes A i≠1/2 := by
    have e : (0:Fin 10)∈Finset.univ \ middleSlots := by decide
    exact ⟨E 0,Finset.mem_map.mpr ⟨0,e,rfl⟩,outerClock 0 (Finset.mem_sdiff.mp e).2⟩
  have global := actual_pair_reflection_from_six o F.width lo ng hd dirty outer six sampleReflect off
  have ref (i : Fin 10) : ∃ j,c i+c j=1 ∧ z i=z j := by
    obtain ⟨p,pp⟩ := global (F.spine.node i)
    obtain ⟨j,rfl⟩ := F.all p
    exact ⟨j,pp⟩
  have pure : normalizedDefect A g∈zeroSpace A 2 := by
    have eq : normalizedDefect A g=(g^2)⁻¹ • monomialStageDefect A 1 := by
      funext i
      exact div_eq_inv_mul _ _
    rw [eq]
    exact (zeroSpace A 2).smul_mem _ (monomialStageDefect_mem A 1)
  have pairs := clock_defect_pairs_injective o F.width.le lo
    (fun i=>(hd i).trans_ne ng) pure (fun i=>div_ne_zero (dirty i) (pow_ne_zero _ ng))
  have inj : Function.Injective (fun i=>(c i,z i)) :=
    fun i j h=>F.spine.node.injective (pairs h)
  have eq : (Finset.univ.filter (fun i : Fin s=>nodes A i=1/2))=
      M.map (middleEmbedding.trans E) := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,rfl⟩ := F.all i
      have hj : c j=1/2 := (Finset.mem_filter.mp hi).2
      have present : j∈middleSlots := by
        by_contra h
        exact outerClock j h hj
      obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp present
      exact Finset.mem_map.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,rfl⟩
    · intro hi
      obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hp).2⟩
  rw [eq,Finset.card_map] at two
  exact ⟨M,two,fun i=>by simp only [M,c,Finset.mem_filter,Finset.mem_univ,true_and],
    outerClock,inj,ref,outerReflect⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Accelerator
