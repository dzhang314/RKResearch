module
public import ERK12WidthEighteenMinimumRetainedAffinePivot
public import ERK12WidthEighteenMinimumRetainedPaidTrace
public import ERK12WidthEighteenAlignedStableSevenExactMasks
public import ERK12WidthEighteenScoreSupportMask
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint ERK11PaidPrefix ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix Classical BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

theorem minimum_retained_six_embed_exterior {t : Fin 18} (prot : MinimumProtectedAligned A b t)
    (Q : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Q.kept cut)
    {i : Fin 6} (inside : i.val<5) : sharpSixEmbed C i∈sharpRetainedExterior Q cut := by
  have last := (minimum_retained_six_embed_protected prot C).2
  have tail : sharpSixEmbed C i∈retainedAtOrAfter Q.kept cut := by
    rw [←sharpSixEmbed_exact C]
    exact mem_sliceSlots.mpr ⟨i,rfl⟩
  refine Finset.mem_erase.mpr ⟨?_,tail⟩
  rw [←last]
  intro same
  have eq := (sharpSixEmbed C).injective same
  have := congrArg Fin.val eq
  change i.val=5 at this
  omega

/-- An actual E6 column supported on the retained six, with at
least one exterior read, has nonzero fifth ordinary tap. The terminal
read may be nonzero (unlike an exterior-only witness). -/
theorem actual_minimum_retained_newton_top_of_exterior_read
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b)
    {t : Fin 18} (D : MinimumAlignedDelayed A b t) (prot : MinimumProtectedAligned A b t)
    (Q : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Q.kept cut)
    (active : ∀ i∈sharpRetainedExterior Q cut,quadraticSeed A b i≠0)
    (distinct : Set.InjOn (reflectedClock A) (sharpRetainedExterior Q cut : Set (Fin 18)))
    {v : Fin 18→K} (grade : v∈treeSpace A 6)
    (support : ∀ i∉retainedAtOrAfter Q.kept cut,v i=0)
    (seen : ∃ i : Fin 6,i.val<5 ∧ readPhysical (sharpSixEmbed C) v i≠0) :
    tap A b 5 v≠0 := by
  let e := sharpSixEmbed C
  let M := physicalSliceMatrix e Q.reduced
  let b' := readPhysical e b
  let y := readPhysical e (reflectedClock A)
  let h := readPhysical e (quadraticSeed A b)
  let w := readPhysical e v
  obtain ⟨ep,et⟩ := minimum_retained_six_embed_protected prot C
  have extActive (i : Fin 6) (hi : i.val<5) : h i≠0 :=
    active (e i) (minimum_retained_six_embed_exterior prot Q C hi)
  have extDistinct (i j : Fin 6) (hi : i.val<5) (hj : j.val<5) (same : y i=y j) : i=j :=
    e.injective (distinct (minimum_retained_six_embed_exterior prot Q C hi)
      (minimum_retained_six_embed_exterior prot Q C hj) same)
  have ht : h 5=0 := by change quadraticSeed A b (e 5)=0; rw [et]; exact prot.terminalH
  have yt : y 5=0 := by change reflectedClock A (e 5)=0; rw [et]; exact prot.terminal
  have pB : b' 4≠0 := by change b (e 4)≠0; rw [ep]; exact prot.penLive
  have pY : y 4≠0 := by change reflectedClock A (e 4)≠0; rw [ep]; exact prot.penOffUnit
  have pH : h 4=-(b' 4*y 4^2) := by
    change quadraticSeed A b (e 4)=-(b (e 4)*(reflectedClock A (e 4))^2)
    rw [ep]
    exact prot.penH
  have tB : b' 5≠0 := by change b (e 5)≠0; rw [et]; exact prot.lastLive
  have edge : M 5 4≠0 := by
    change physicalSliceMatrix (sharpSixEmbed C) Q.reduced 5 4≠0
    rw [actual_minimum_retained_pen_to_terminal prot Q C]
    intro zero
    apply prot.betaPen
    rw [mat_transpose_penultimate strict,zero,zero_mul]
  have gap : y 3≠y 4 := fun eq=>(by decide : (3:Fin 6)≠4)
    (extDistinct 3 4 (by decide) (by decide) eq)
  obtain ⟨L,deg,live,law,pen⟩ := actual_minimum_retained_affine_pivot strict ho D prot Q C
    (extActive 3 (by decide)) gap
  obtain ⟨hPay,bPay⟩ := actual_minimum_retained_newton_moment_payment strict ho D Q C grade support
  have top := raw_distinct_newton_top_visible (A:=M) (b:=b') (h:=h) (y:=y) (v:=w)
    (physicalSliceMatrix_strict e (Q.reduced_strict strict))
    extActive extDistinct ht yt pB pY pH tB edge
    (actual_minimum_retained_quadratic_adjoint strict D prot Q C)
    L deg live law pen seen hPay bPay
  have trace := (actual_minimum_retained_six_paid_trace strict ho prot Q C grade support).2 5
  change tap M b' 5 w=tap A b 5 v at trace
  rwa [trace] at top

/-- At minimum original sextic rank, the true E6 contains some
nonzero vector supported on the retained six and seen in their first
five rows. The one living weighted line rules out a false
terminal-only solution; no numerical tail distinctness is needed. -/
theorem actual_minimum_retained_six_has_exterior_seed
    (strict : ∀ i k, i ≤ k → A i k=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) {t : Fin 18}
    (P : MinimumProtectedAligned A b t) (Q : SharpPaidRetraction A b)
    {cut : Fin 18} (C : SharpRetainedCut Q.kept cut)
    {ρ : Fin 18→K} (dual : ρ∈annih (treeSpace A 6)) (live : ρ t≠0) :
    ∃ v : Fin 18→K,v∈treeSpace A 6 ∧
      (∀ i∉retainedAtOrAfter Q.kept cut,v i=0) ∧
      ∃ i : Fin 6,i.val<5 ∧ readPhysical (sharpSixEmbed C) v i≠0 := by
  let e := sharpSixEmbed C
  let S := retainedAtOrAfter Q.kept cut
  let E := treeSpace A 6
  let M := scoreSpace K S
  let V := M⊓E
  have six : S.card=6 := by
    change (retainedAtOrAfter Q.kept cut).card=6
    rw [retainedAtOrAfter_card C.kept,C.five]
  have ms : finrank K M=6 := (score_space_rank (K:=K) S).trans six
  have e13 : finrank K E=13 := by
    change WidthTreeRank A 6=13
    rw [(actual_width_eighteen_frame strict ho).numerical6,f6]
  have cap : finrank K (M⊔E : Submodule K (Fin 18→ K))≤ 18 := by
    have d := Submodule.finrank_mono (show M⊔E≤ (⊤ : Submodule K (Fin 18→ K)) from le_top)
    rwa [finrank_top,Module.finrank_fin_fun] at d
  have dims := Submodule.finrank_sup_add_finrank_inf_eq M E
  change finrank K (M⊔E : Submodule K (Fin 18→ K))+finrank K V=finrank K M+finrank K E at dims
  have nb : V≠⊥ := by
    intro eq
    rw [eq,finrank_bot] at dims
    omega
  obtain ⟨v,vV,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nb
  obtain ⟨vM,vE⟩ := Submodule.mem_inf.mp vV
  have support : ∀ i∉S,v i=0 := mem_score_space.mp vM
  refine ⟨v,vE,support,?_⟩
  by_contra! none
  have eEnd : e 5=t := (minimum_retained_six_embed_protected P C).2.trans P.lastPhysical.symm
  have only (i : Fin 18) (ne : i≠t) : v i=0 := by
    by_cases before : i∈S
    · have inside : i∈sliceSlots e := by rw [sharpSixEmbed_exact C]; exact before
      obtain ⟨j,hj⟩ := mem_sliceSlots.mp inside
      have le : j.val<5 := by
        by_contra! late
        have jm := j.isLt
        have eq : j=(5:Fin 6) := Fin.ext (by change j.val=5; omega)
        rw [eq,eEnd] at hj
        exact ne hj.symm
      rw [←hj]
      exact none j le
    · exact support i before
  have test := mem_annih.mp dual v vE
  have single : row ρ v=ρ t*v t := by
    rw [row_apply,dotProduct]
    exact Finset.sum_eq_single _ (fun i _ ni=>by rw [only i ni,mul_zero]) (by simp)
  rw [single] at test
  have zeroAt : v t=0 := (mul_eq_zero.mp test).resolve_left live
  apply nz
  funext i
  by_cases eq : i=t
  · rw [eq]
    exact zeroAt
  · exact only i eq

#print axioms minimum_retained_six_embed_exterior
#print axioms actual_minimum_retained_newton_top_of_exterior_read
#print axioms actual_minimum_retained_six_has_exterior_seed

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
