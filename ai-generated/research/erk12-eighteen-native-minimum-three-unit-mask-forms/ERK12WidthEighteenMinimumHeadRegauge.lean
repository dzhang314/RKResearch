module
public import ERK12WidthEighteenMinimumLiveHead

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse RKCert.OneEscape RKCert.Endpoint Module
open scoped Matrix Classical
noncomputable section

variable {K : Type*} [Field K]

section Generic
variable {V : Type*} [AddCommGroup V] [Module K V]
    {T : V→ₗ[K] V} {U : Submodule K V} {v w : V}

/-- In an invariant core, replacing a generating head by a
congruent actual column preserves every finite clock chain. -/
theorem clock_chain_eq_of_head_diff_mem (stable : U.map T≤U)
    (same : v-w∈U) (n : ℕ) : chain T U v n=chain T U w n := by
  have power (k : ℕ) : (T^k) (v-w)∈U := by
    induction k with
    | zero => simpa only [pow_zero,Module.End.one_eq_id,LinearMap.id_apply] using same
    | succ k ih =>
      rw [pow_succ',Module.End.mul_eq_comp,LinearMap.comp_apply]
      exact stable (Submodule.mem_map_of_mem ih)
  have diff (k : ℕ) : (T^k) v-(T^k) w∈U := by rw [←map_sub]; exact power k
  have hV := (clock_chain_le_iff (T:=T) (U:=U) (w:=v) n).mp le_rfl
  have hW := (clock_chain_le_iff (T:=T) (U:=U) (w:=w) n).mp le_rfl
  apply le_antisymm
  · apply (clock_chain_le_iff n).mpr
    refine ⟨hW.1,fun k hk=>?_⟩
    have inW := (chain T U w n).add_mem (hW.1 (diff k)) (hW.2 k hk)
    rwa [sub_add_cancel] at inW
  · apply (clock_chain_le_iff n).mpr
    refine ⟨hV.1,fun k hk=>?_⟩
    have inV := (chain T U v n).sub_mem (hV.2 k hk) (hV.1 (diff k))
    rwa [sub_sub_cancel] at inV

end Generic

/-- This changes only a representative of the original invariant
quotient head. It changes neither any stage, any b weight, nor
the set of genuinely escaping clock blocks. -/
theorem minimum_live_head_regauge {A : Matrix (Fin 18) (Fin 18) K} {r : ℕ}
    {U : Submodule K (Fin 18→K)} {w v : Fin 18→K}
    (Head : MinimumLiveHead A r U w) (same : v-w∈U) :
    MinimumLiveHead A r U v := by
  let c := nodes A
  have mask := clock_mask_invariant (fun u (uU : u∈U)=>Head.stable (Submodule.mem_map_of_mem uU))
  have block (a : K) : blockMask c a v-blockMask c a w∈U := by
    have h := mask a (v-w) same
    have eq : blockMask c a (v-w)=blockMask c a v-blockMask c a w := by
      funext i
      by_cases z : c i=a <;> simp [blockMask,z]
    rw [eq] at h
    exact h
  have labels : HeadFiber.escapeSites c v U=HeadFiber.escapeSites c w U := by
    ext a
    have sameMarks : blockMask c a v∈U ↔ blockMask c a w∈U := by
      constructor
      · intro vU
        have e := U.sub_mem vU (block a)
        rwa [sub_sub_cancel] at e
      · intro wU
        have e := U.add_mem (block a) wU
        rwa [sub_add_cancel] at e
    simp only [HeadFiber.escapeSites,Finset.mem_filter,sameMarks]
  have eq (n : ℕ) := clock_chain_eq_of_head_diff_mem Head.stable same n
  exact ⟨Head.lengthLower,Head.lengthUpper,Head.stable,Head.inside,Head.maximal,Head.rank,
    Head.five.trans (eq r).symm,Head.six.trans (eq (r+1)).symm,
    (show r+2≤(HeadFiber.escapeSites c v U).card by rw [labels]; exact Head.labels),
    Head.localized⟩

#print axioms clock_chain_eq_of_head_diff_mem
#print axioms minimum_live_head_regauge

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
