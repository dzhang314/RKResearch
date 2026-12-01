module
public import ERKThreeLivingRawPrefixTrace
public import ERK12WidthEighteenRanks
public import ERKThreeLivingRawFirstMarkerModel
public import ERKThreeLivingRawScopeGeometry
public import ERKThreeLivingRawLateCoordinates

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- Exclusion of the first-six part of the exact-eight, entirely raw
width-eighteen order-twelve chart. The three physical living choices
are explicitly chronological; repeated old clock values are allowed.
No actual last-active axis, first adjoint, or signs are assumed. -/
theorem actual_entirely_raw_eight_first_six_chronological_false
    (strict : ∀ l m,l≤m → A l m=0) (ho : HasOrder 12 A b)
    (f5 : finrank K (zeroSpace A 5)=5) (f6 : finrank K (zeroSpace A 6)≤6)
    (raw : zeroSpace A 6≤ghostSpace b)
    (eight : ((physicalZeroSites b).erase 0).card=8)
    {i j k : Fin 18} (ij : i < j) (jk : j < k)
    (bi : b i≠0) (bj : b j≠0) (bk : b k≠0)
    (cx : nodes A i≠0) (cy : nodes A j≠0) (cz : nodes A k≠0)
    (yx : nodes A j≠nodes A i) (zx : nodes A k≠nodes A i) (zy : nodes A k≠nodes A j)
    (first : ∀ l < i,b l≠0 → nodes A l=0)
    (second : ∀ l < j,b l≠0 → nodes A l=0 ∨ nodes A l=nodes A i)
    (third : ∀ l < k,b l≠0 → nodes A l=0 ∨ nodes A l=nodes A i ∨ nodes A l=nodes A j)
    (six : (originalInternalRawBefore b i).card=6) :
    False := by
  have clean (l : Fin 18) (live : b l≠0) (w : Fin 18→K) (p : w∈zeroSpace A 6) : w l=0 :=
    (mul_eq_zero.mp (mem_ghostSpace.mp (raw p) l)).resolve_left live
  obtain ⟨r,r0,ri,_,latest,clock,_,g,e,en,loc,gm⟩ :=
    clean_first_six_original_cubic_model strict ho (by decide) clean bi cx first six
  obtain ⟨u,v,iu,uv,vj,bu,bv⟩ :=
    clean_six_raw_first_requires_two_raw_before_second strict ho (by decide) clean
      ij bi bj cx cy yx first second six
  have cover := raw_prefix_exact_eight_three_late_raw_cover r0 ri iu uv bu bv latest six eight
  have gOld (l : Fin 18) (lr : l < r) : g l=0 := by
    rw [loc l (lr.trans ri),ite_eq_right (ne_of_lt lr)]
  have det (w : Fin 18→K) (pure : w∈zeroSpace A 5) (wOld : ∀ l < r,w l=0) : w=0 :=
    raw_prefix_pure_five_detected_before_marker strict clean ij jk bi bj bk cx cy cz
      yx zx zy third cover en gOld gm pure wOld
  have between (l : Fin 18) (rl : r < l) (li : l < i) :
      nodes A l=0 ∧ ∀ w∈zeroSpace A 6,w l=0 := by
    have live : b l≠0 := fun died=>(not_le_of_gt rl) (latest l li died)
    exact ⟨first l li live,clean l live⟩
  obtain ⟨Mg,R2,MCg,MAg⟩ :=
    raw_prefix_genuine_late_operator_relations strict f5 f6 ri cx clock det
      (clean i bi) between en loc gm
  obtain ⟨d0,ad0,ag0,aag0,B⟩ :=
    raw_prefix_genuine_two_raw_operator_geometry strict clean ri iu uv vj bj cy yx clock
      second cover en loc gm
  exact raw_prefix_late_two_raw_operator_conflict strict uv cx d0 ad0 ag0 aag0 B
    Mg R2 MCg MAg

#print axioms actual_entirely_raw_eight_first_six_chronological_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
