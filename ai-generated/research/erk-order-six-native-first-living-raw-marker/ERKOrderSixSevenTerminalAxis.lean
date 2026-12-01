module
public import RKCert.ReviewedNative.ERKUniform
public import RKCert.ReviewedNative.TerminalCapacity
public import RKCert.ReviewedNative.ReflectedPolynomialBudget

@[expose] public section
namespace RKResearch.Certified.Graded

open RKResearch Reverse Module
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K]
variable {P : Matrix (Fin 7) (Fin 7) K} {w : Fin 7→K}

private theorem order_six_seven_top_live_unit
    (strict : ∀ j k,j≤k → P j k=0) (ho : HasOrder 6 P w) :
    w (Fin.last 6)≠0 ∧ nodes P (Fin.last 6)=1 := by
  have cap := erk_even_midpoint_floor strict ho (q:=3) (by decide) (by decide)
  have aligned : firstSeed P w=0 := by
    by_contra no
    rw [first_dim_one no] at cap
    omega
  have live : w (Fin.last 6)≠0 := by
    intro no
    have all (j : Fin 7) (late : 6≤j.val) : w j=0 := by
      have same : j=Fin.last 6 := Fin.ext (by change j.val=6; have :=j.isLt; omega)
      rw [same,no]
    have h : 6≤7 := by decide
    have ord := prefix_hasOrder_of_suffix_zero strict ho h all
    have cut := erk_even_midpoint_floor (prefix_strict_lower strict h) ord
      (q:=3) (by decide) (by decide)
    omega
  have last : LastActive w (Fin.last 6) :=
    ⟨live,fun j later=>(not_lt_of_ge (Fin.le_last j) later).elim⟩
  exact ⟨live,last.node_eq_one strict aligned⟩

private theorem order_six_seven_quadratic_seed_ne_zero
    (strict : ∀ j k,j≤k → P j k=0) (ho : HasOrder 6 P w) :
    quadraticSeed P w≠0 := by
  classical
  let v := reflectedStageWeight P w 1
  have vNZ : v≠0 := by
    intro z
    have m := reflected_power_mass ho 1 (by decide)
    have e : reflectedProbe P w 0 1 1=row v 1 := by
      simp only [reflectedProbe,pow_zero,mul_one,v]
    rw [e,z] at m
    simp at m
  let S := Finset.univ.filter (fun j=>v j≠0)
  have ne : S.Nonempty := by
    by_contra n
    apply vNZ
    funext j
    by_contra p
    exact n ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩⟩
  let t := S.max' ne
  have vt : v t≠0 := (Finset.mem_filter.mp (S.max'_mem ne)).2
  have zAfter (j : Fin 7) (h : t < j) : v j=0 := by
    by_contra p
    have m : j∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩
    exact (not_le_of_gt h) (S.le_max' j m)
  have bt : w t≠0 := by
    intro z
    apply vt
    change w t*(reflectedClock P t)^1=0
    rw [z,zero_mul]
  have yt : reflectedClock P t≠0 := by
    intro z
    apply vt
    change w t*(reflectedClock P t)^1=0
    rw [pow_one,z,mul_zero]
  have endZero : (Pᵀ*ᵥv) t=0 := transpose_tail_zero strict zAfter le_rfl
  intro h
  have u := congrFun h t
  change ((2:ℕ):K)*(Pᵀ*ᵥv) t-w t*(reflectedClock P t)^2=0 at u
  rw [endZero,mul_zero,zero_sub,neg_eq_zero] at u
  exact (mul_ne_zero bt (pow_ne_zero _ yt)) u

/-- At the even uniform order-six floor of seven stages, the
literal original terminal is live and unit-clock, and its
coordinate belongs to the genuine grade-three numerical space. -/
theorem order_six_seven_stage_terminal_axis
    (strict : ∀ j k,j≤k → P j k=0) (ho : HasOrder 6 P w) :
    w (Fin.last 6)≠0 ∧ nodes P (Fin.last 6)=1 ∧
      coordinate (K:=K) (Fin.last 6)∈treeSpace P 3 := by
  obtain ⟨live,unit⟩ := order_six_seven_top_live_unit strict ho
  have lo : 2≤finrank K (zeroSpace P 3) := zeroSpace_finrank strict ho (n:=2) (by decide)
  have hi := erk_even_midpoint_budget strict ho (q:=3) (by decide) (by decide)
  have ft : finrank K (zeroSpace P 3)=2 := by omega
  have et := erk_midpoint_tree_rank strict ho (q:=3) (by decide) (by decide)
  have nE : finrank K (treeSpace P 3)=6 := by omega
  have aw := finrank_annih (treeSpace P 3)
  rw [Fintype.card_fin,nE] at aw
  have nW : finrank K (annih (treeSpace P 3))=1 := by omega
  let h := quadraticSeed P w
  have liveH : h≠0 := order_six_seven_quadratic_seed_ne_zero strict ho
  have inW : h∈annih (treeSpace P 3) := reflectedStageRow_annih ho 3 1 (by decide)
  have span : K ∙ h=annih (treeSpace P 3) := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem ..).mpr inW) (by rw [finrank_span_singleton liveH,nW])
  have tail (j : Fin 7) (late : Fin.last 6 < j) :
      reflectedStageWeight P w 1 j=0 := (not_lt_of_ge (Fin.le_last j) late).elim
  have noTap : (Pᵀ*ᵥreflectedStageWeight P w 1) (Fin.last 6)=0 :=
    transpose_tail_zero strict tail le_rfl
  have clock0 : reflectedClock P (Fin.last 6)=0 := by
    change 1-nodes P (Fin.last 6)=0
    rw [unit,sub_self]
  have hAt : h (Fin.last 6)=0 := by
    change ((2:ℕ):K)*(Pᵀ*ᵥreflectedStageWeight P w 1) (Fin.last 6)-
      w (Fin.last 6)*(reflectedClock P (Fin.last 6))^2=0
    rw [noTap,clock0,zero_pow (by decide : (2:ℕ)≠0),mul_zero,mul_zero,sub_zero]
  refine ⟨live,unit,coordinate_mem_of_annih_zero (treeSpace P 3) (Fin.last 6) ?_⟩
  intro v vin
  rw [←span] at vin
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp vin
  rw [Pi.smul_apply,hAt,smul_zero]

#print axioms order_six_seven_stage_terminal_axis

end
end RKResearch.Certified.Graded
end
