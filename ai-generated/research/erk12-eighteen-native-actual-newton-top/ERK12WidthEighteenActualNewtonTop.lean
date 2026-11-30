module
public import ERK12WidthEighteenNewtonMomentPayment
public import ERK12WidthEighteenNewtonSeed
public import ERK12WidthEighteenAffineJoin
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial ERK11PaidPrefix ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

theorem sharpSixEmbed_exterior (prot : SharpProtectedSuccessors A b)
    (Q : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Q.kept cut)
    {i : Fin 6} (inside : i.val<5) : sharpSixEmbed C i∈sharpRetainedExterior Q cut := by
  have last := (actual_sharp_six_embed_protected prot C).2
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

/-- Realized ordinary quadratic adjoint in the retained slice,
with literal original h rather than a new seed computed from
the shortened advance. -/
theorem actual_sharp_retained_quadratic_adjoint
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (Q : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Q.kept cut) :
    let e := sharpSixEmbed C
    let M := physicalSliceMatrix e Q.reduced
    let y := readPhysical e (reflectedClock A)
    let b' := readPhysical e b
    let h := readPhysical e (quadraticSeed A b)
    (2:K) • mat M.transpose (fun i=>y i*b' i)=(fun i=>y i^2*b' i)+h := by
  dsimp only
  obtain ⟨P,deg,pen,_,law⟩ :=
    actual_sharp_restrict_newton_b strict ho f6 Q C 1 (by decide) (by decide)
  let x := reflectedClock A penultimate18
  have eq : P=1 := by
    apply sub_eq_zero.mp
    apply eq_zero_of_degree_lt_of_eval_finset_eq_zero ({x}:Finset K)
    · rw [Finset.card_singleton]
      exact (degree_sub_le P 1).trans_lt (max_lt_iff.mpr ⟨deg,by simp⟩)
    · intro z hz
      rw [Finset.mem_singleton.mp hz,eval_sub,eval_one]
      have e : P.eval x=1 := by
        change P.eval x=x^0 at pen
        rwa [pow_zero] at pen
      rw [e,sub_self]
  let e := sharpSixEmbed C
  let M := physicalSliceMatrix e Q.reduced
  let y := readPhysical e (reflectedClock A)
  let wb := readPhysical e b
  let h := readPhysical e (quadraticSeed A b)
  change (2:K)•mat M.transpose (clockWeightedPower wb y 1)=
    clockWeightedPower wb y 2+clockWeightedPolynomial h y P at law
  rw [eq] at law
  have bPow : clockWeightedPower wb y 1=(fun i=>y i*wb i) := by
    ext i
    simp only [clockWeightedPower,clockWeightedRow,pow_one]
  rw [bPow] at law
  refine law.trans ?_
  ext i
  simp only [clockWeightedPower,clockWeightedPolynomial,clockWeightedRow,Pi.add_apply,eval_one,one_mul] <;> rfl

/-- The actual distinct active Newton tail has a genuine original
grade-six column with nonzero fifth ordinary tap. More strongly,
every nonzero original E6 vector supported in this exact exterior
has that top visibility. No quadratic or cubic leader is assumed. -/
theorem actual_sharp_newton_top_of_exterior
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (Q : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Q.kept cut)
    (active : ∀ i∈sharpRetainedExterior Q cut,quadraticSeed A b i≠0)
    (distinct : Set.InjOn (reflectedClock A) (sharpRetainedExterior Q cut : Set (Fin 18)))
    {v : Fin 18→K} (grade : v∈treeSpace A 6) (nz : v≠0)
    (support : ∀ i∉sharpRetainedExterior Q cut,v i=0) :
    tap A b 5 v≠0 := by
  let e := sharpSixEmbed C
  let M := physicalSliceMatrix e Q.reduced
  let b' := readPhysical e b
  let y := readPhysical e (reflectedClock A)
  let h := readPhysical e (quadraticSeed A b)
  let w := readPhysical e v
  have prot := actual_sharp_protected_successors_native strict ho f6
  obtain ⟨ep,et⟩ := actual_sharp_six_embed_protected prot C
  have extActive (i : Fin 6) (hi : i.val<5) : h i≠0 :=
    active (e i) (sharpSixEmbed_exterior prot Q C hi)
  have extDistinct (i j : Fin 6) (hi : i.val<5) (hj : j.val<5) (same : y i=y j) : i=j :=
    e.injective (distinct (sharpSixEmbed_exterior prot Q C hi)
      (sharpSixEmbed_exterior prot Q C hj) same)
  have full : ∀ i∉retainedAtOrAfter Q.kept cut,v i=0 :=
    fun i off=>support i (fun yes=>off (Finset.mem_erase.mp yes).2)
  have seen : ∃ i : Fin 6,i.val<5 ∧ w i≠0 := by
    by_contra none
    apply nz
    ext i
    by_cases inside : i∈sharpRetainedExterior Q cut
    · obtain ⟨x,eq⟩ := Finset.mem_erase.mp inside
      have exactTail : i∈sliceSlots e := by rw [sharpSixEmbed_exact C];exact eq
      obtain ⟨j,read⟩ := mem_sliceSlots.mp exactTail
      have on : j.val<5 := by
        by_contra! late
        have je : j=(5:Fin 6) := Fin.ext (by change j.val=5;have :=j.isLt;omega)
        rw [je,et] at read
        exact x read.symm
      rw [←read]
      exact not_ne_iff.mp (fun nonzero=>none ⟨j,on,nonzero⟩)
    · exact support i inside
  have ht : h 5=0 := by change quadraticSeed A b (e 5)=0; rw [et]; exact prot.lastH
  have yt : y 5=0 := by
    change reflectedClock A (e 5)=0
    rw [et]
    change (1:K)-nodes A (Fin.last 17)=0
    rw [prot.lastUnit,sub_self]
  have pB : b' 4≠0 := by change b (e 4)≠0; rw [ep]; exact prot.penLive
  have pY : y 4≠0 := by
    intro zero
    apply prot.penOffUnit
    change reflectedClock A (e 4)=0 at zero
    rw [ep] at zero
    exact (sub_eq_zero.mp zero).symm
  have pH : h 4=-(b' 4*y 4^2) := by
    change quadraticSeed A b (e 4)=-(b (e 4)*(reflectedClock A (e 4))^2)
    rw [ep]
    exact prot.penH
  have tB : b' 5≠0 := by change b (e 5)≠0; rw [et]; exact prot.lastLive
  have edge : M 5 4≠0 := by
    change physicalSliceMatrix (sharpSixEmbed C) Q.reduced 5 4≠0
    rw [actual_sharp_retained_pen_to_terminal prot Q C]
    exact prot.feeds
  have gap : y 3≠y 4 := fun eq=>(by decide : (3:Fin 6)≠4)
    (extDistinct 3 4 (by decide) (by decide) eq)
  obtain ⟨L,deg,live,pen,law⟩ := actual_sharp_affine_pivot_live strict ho f6 Q C
    (extActive 3 (by decide)) gap
  obtain ⟨hPay,bPay⟩ := actual_sharp_newton_retained_moment_payment strict ho f6 Q C grade full
  have top := raw_distinct_newton_top_visible (A:=M) (b:=b') (h:=h) (y:=y) (v:=w)
    (physicalSliceMatrix_strict e (Q.reduced_strict strict))
    extActive extDistinct ht yt pB pY pH tB edge
    (actual_sharp_retained_quadratic_adjoint strict ho f6 Q C)
    L deg live law pen seen hPay bPay
  have trace := (actual_sharp_six_paid_trace strict ho f6 Q C grade full).2 5
  change tap M b' 5 w=tap A b 5 v at trace
  rwa [trace] at top

#print axioms sharpSixEmbed_exterior
#print axioms actual_sharp_retained_quadratic_adjoint
#print axioms actual_sharp_newton_top_of_exterior

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
