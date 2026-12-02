module

public import RKReverseLowMerge
public import RKFixedLobattoDoubling
public import RKFiniteSignedClockPools
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Terminal exception on the fixed reflected Lobatto score grid -/
namespace RKResearch.Certified.Graded.Reverse.TwoNode

open RKResearch.Certified.Graded RKResearch.Certified.Graded.FixedLobattoDoubling
open scoped Classical

noncomputable section
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}

/-- The genuinely compensated reverse rows, with the actual physical
origin removed only from the measured prefix. A raw origin is allowed:
its earlier raw peers at reflected one must have individually silent
quadratic and advance reads. No claim is made about either read at
the final unmeasured origin itself. -/
structure FixedLobattoOriginFrame (ord : Fin s ≃ Fin s)
    (y b d g : Fin s→K) (a : K) (o : Fin s) : Prop where
  originLast : ∀ i,i≠o → ord i<ord o
  originOne : y o=1
  scores : 6≤(physicalWeightedClocks y b).card
  pivot : a∈physicalWeightedClocks y b
  grid : ∀ i,b i≠0 → y i=0 ∨ y i=1 ∨ interiorQuintic (y i)=0
  uniqueOne : ∀ i j,b i≠0 → b j≠0 → y i=1 → y j=1 → i=j
  liveOriginNotPivot : b o≠0 → a≠1
  rawPeersQuiet : b o=0 → ∀ i,i≠o → y i=1 → b i=0 → d i=0 ∧ g i=0

/-- The exact fixed-score and origin charges discharge the only doubled
repeat in the low-four causal comparison. This is over characteristic
zero without use of an independent reverse tableau or positivity of
individual weights. The fixed-grid and origin data remain hypotheses. -/
theorem fixed_lobatto_low_reverse_prefix_false
    (ord : Fin s ≃ Fin s) (N : (Fin s→K) →ₗ[K] (Fin s→K))
    (causal : Causal ord N) (y b d g : Fin s→K) {a : K} (a0 : a≠0)
    (R : LocalizedLowRows N y b d g a) (o : Fin s)
    (data : FixedLobattoOriginFrame ord y b d g a o) : False := by
  let H := mergedHead y b d a
  let G := a⁻¹ • g
  have value (i : Fin s) : H i=y i*b i+(2/a)*d i := mergedHead_apply y b d a i
  have yz (i : Fin s) (zero : y i=0) : H i=0 := by
    rw [value i,zero,R.support i (by rw [zero]; exact a0.symm)]
    simp
  have hSite (i : Fin s) (live : H i≠0) : y i∈physicalWeightedClocks y b := by
    by_cases same : y i=a
    · rw [same]
      exact data.pivot
    · apply mem_physical_weighted_clocks.mpr
      refine ⟨i,rfl,?_⟩
      intro quiet
      apply live
      rw [value i,R.support i same,quiet,mul_zero,mul_zero,add_zero]
  have hGrid (i : Fin s) (live : H i≠0) : y i=1 ∨ interiorQuintic (y i)=0 := by
    obtain ⟨r,e,br⟩ := mem_physical_weighted_clocks.mp (hSite i live)
    rcases data.grid r br with zero|one
    · exact (live (yz i (e.symm.trans zero))).elim
    · rwa [e] at one
  have guards (i k j : Fin s) (_ : ord i<ord k) (kj : ord k<ord j)
      (jo : (ord j).val<(ord o).val) (hi : H i≠0) (hk : H k≠0)
      (double : y k=2*y i) (atSame : y j=y k) : H j=0 ∧ G j=0 := by
    have ko : k≠o := by
      intro eq
      subst k
      exact (not_lt_of_ge jo.le) kj
    have jo' : j≠o := by
      intro eq
      subst j
      exact (lt_irrefl _) jo
    have ky : y k=1 := doubled_nonzero_fixed_score_ends_at_one (hGrid i hi) (hGrid k hk) double
    have jy : y j=1 := atSame.trans ky
    by_cases originRaw : b o=0
    · have bk : b k≠0 := by
        intro raw
        apply hk
        have dk := (data.rawPeersQuiet originRaw k ko ky raw).1
        rw [value k,dk,raw,mul_zero,mul_zero,add_zero]
      have bj : b j=0 := by
        by_contra live
        have eq := data.uniqueOne k j bk live ky jy
        exact (ne_of_lt kj) (congrArg ord eq)
      obtain ⟨dj,gj⟩ := data.rawPeersQuiet originRaw j jo' jy bj
      exact ⟨by rw [value j,dj,bj,mul_zero,mul_zero,add_zero],by simp [G,gj]⟩
    · have bk : b k=0 := by
        by_contra live
        exact ko (data.uniqueOne k o live originRaw ky data.originOne)
      have ka : y k≠a := by rw [ky]; exact (data.liveOriginNotPivot originRaw).symm
      exact (hk (by rw [value k,R.support k ka,bk,mul_zero,mul_zero,add_zero])).elim
  have enough (t u : K) :
      ∃ i,(ord i).val<(ord o).val ∧ H i≠0 ∧ y i≠t ∧ y i≠u := by
    let T : Finset K := {0,a,1,t,u}
    have cap : T.card≤5 := calc
      T.card ≤ ({a,1,t,u}:Finset K).card+1 := Finset.card_insert_le _ _
      _ ≤ (({1,t,u}:Finset K).card+1)+1 :=
        Nat.add_le_add_right (Finset.card_insert_le _ _) _
      _ ≤ ((({t,u}:Finset K).card+1)+1)+1 :=
        Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) _) _
      _ ≤ (((( {u}:Finset K).card+1)+1)+1)+1 :=
        Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) _) _) _
      _ = 5 := by simp
    have find : ∃ i,b i≠0 ∧ y i∉T := by
      by_contra! no
      have sub : physicalWeightedClocks y b⊆T := by
        intro x hx
        obtain ⟨i,e,live⟩ := mem_physical_weighted_clocks.mp hx
        rw [←e]
        exact no i live
      have impossible := data.scores.trans ((Finset.card_le_card sub).trans cap)
      omega
    obtain ⟨i,live,out⟩ := find
    have z0 : y i≠0 := fun e=>out (by simp [T,e])
    have za : y i≠a := fun e=>out (by simp [T,e])
    have zo : i≠o := by
      intro e
      subst i
      exact out (by simp [T,data.originOne])
    refine ⟨i,data.originLast i zo,?_,fun e=>out (by simp [T,e]),fun e=>out (by simp [T,e])⟩
    rw [value i,R.support i za,mul_zero,add_zero]
    exact mul_ne_zero z0 live
  exact two_node_confinement_on_prefix ord N causal y H G
    (four_low_rows_from_localized a0 R) (ord o).val yz guards enough

#print axioms fixed_lobatto_low_reverse_prefix_false

end
end RKResearch.Certified.Graded.Reverse.TwoNode
end
