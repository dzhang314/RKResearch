module

public import RKCert.ReviewedNative.SDIRKMovingState
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # The first seven actual moving-depth lifts have no virtual copies -/

namespace RKResearch.Certified.SDIRKReusableCohorts

open NewtonTail ParametricNodalMoments PaidClockWeightSchedule TwoOrderMomentTail
open scoped Matrix BigOperators

private theorem ramp_marks_bound {n : ℕ} (cap : n≤106) :
    (∑ m ∈ Finset.Ico 99 n, movingMarks m) ≤ 220 := by
  have incl : Finset.Ico 99 n ⊆ Finset.Ico 99 106 := by
    intro m hm
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hm
    exact Finset.mem_Ico.mpr ⟨lo,hi.trans_le cap⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => Nat.zero_le _)).trans ?_
  have parts : Finset.Ico 99 106 = insert 99 (Finset.Ico 100 106) := by
    ext u
    simp only [Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [parts,Finset.sum_insert (by simp)]
  have rest : (∑ u ∈ Finset.Ico 100 106, movingMarks u) ≤ 120 := calc
    _ ≤ ∑ _u ∈ Finset.Ico 100 106, 20 := by
      apply Finset.sum_le_sum
      intro u hu
      obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hu
      rw [movingMarks,ite_eq_right (by omega),movingDepth_on_ramp (by omega)]
      omega
    _ = 120 := by simp [Nat.card_Ico]
  change 99 + _ ≤ 220
  omega

set_option maxHeartbeats 1000000 in
/-- A whole paid depth increase on the short ramp, with no assumed
scalar sites, fresh rooted values, or copy donors. It retains every
earlier birth at its old physical indices, chooses the new clocks
against the still-live history, and pays both banks for the next step. -/
theorem MovingState.exists_paidRampSucc {K : Type*} [Field K] [Fintype K]
    {P m old : ℕ} (S : MovingState K P m old) (ramp : m<106)
    (scope : 2*(m+1)+1≤P) (wide : 5*P<Fintype.card K) (paid : (P.factorial : K) ≠ 0) :
    Nonempty (MovingState K P (m+1) (old+(2*(m+1)+2))) := by
  classical
  let n := m+1
  let k := movingDepth m+1
  have nlo : 100≤n := by have := S.first; dsimp [n]; omega
  have nhi : n≤106 := by dsimp [n]; omega
  have knew : movingDepth n = k := by
    rw [movingDepth_on_ramp nhi]
    unfold k
    rw [movingDepth_on_ramp (by omega)]
    have := S.first
    dsimp [n]
    omega
  have kpos : 0<k := by dsimp [k]; omega
  have ksmall : k≤7 := by
    rw [← knew, movingDepth_on_ramp nhi]
    omega
  have nextSmall : k+1<n := by omega
  let prep := 2*(k+1)
  let high := n+3-prep
  have freshWidth : prep+high = n+3 := by dsimp [high,prep]; omega
  have markEq : movingMarks n = 2*k+6 := by simp [movingMarks, show n≠99 by omega, knew]
  let take : Fin (movingMarks n) ↪ Fin high := Fin.castLEEmb (by
    rw [markEq]; dsimp [high,prep]; omega)
  let prepPlace := Fin.castAddEmb (n:=prep) high
  let highPlace : Fin high ↪ Fin (prep+high) := Fin.natAddEmb prep
  let markPlace := take.trans highPlace
  let twoPlace : Fin 2 ↪ Fin (movingMarks n) := Fin.castLEEmb (by rw [markEq]; omega)
  let deepPlace : Fin (2*(k+1)) ↪ Fin (movingMarks n) := Fin.castLEEmb (by rw [markEq]; omega)
  let pre : Finset (Fin (prep+high)) := Finset.univ.image prepPlace
  let base : Finset (Fin (movingMarks n)) := Finset.univ.image twoPlace
  let deep : Finset (Fin (movingMarks n)) := Finset.univ.image deepPlace
  let bank : Option Bool → Finset (Fin (prep+high)) :=
    fun t => match t with
    | none => pre
    | some false => base.image markPlace
    | some true => deep.image markPlace
  let rank : Option Bool → ℕ :=
    fun t => match t with
    | none => n-k-2
    | some false => n-1
    | some true => n-k-1
  have countPre : pre.card = 2*(k+1) := by
    simp [pre, Finset.card_image_of_injective _ prepPlace.injective, prep]
  have countBase : base.card = 2 := by
    simp [base, Finset.card_image_of_injective _ twoPlace.injective]
  have countDeep : deep.card = 2*(k+1) := by
    simp [deep, Finset.card_image_of_injective _ deepPlace.injective]
  have bankPaid (t : Option Bool) : (bank t).card+2*rank t+1≤P := by
    have HP : 2*n+1≤P := scope
    rcases t with _ | (_|_) <;>
      simp [bank,rank,countPre,countBase,countDeep,Finset.card_image_of_injective _ markPlace.injective]
      <;> omega
  let pin : Fin (n-1) → K := reflectedSite 1
  let pins := (Finset.univ : Finset (Fin (P/2))).image (reflectedSite (1 : K))
  let live := eligibleCohorts movingDepth 99 n
  have valid (u : ℕ) (hu : u∈live) : 99≤u ∧ u<n :=
    ⟨(mem_eligibleCohorts.mp hu).1,(mem_eligibleCohorts.mp hu).2.1⟩
  let inventory := S.placed.inventory live valid (d:=0) (fun _ _ => Nat.zero_le _)
  let older := (Finset.univ : Finset (PlacedHistory.Inventory movingMarks live)).image inventory.clock
  let blocked := pins ∪ older
  have pinsWidth : pins.card≤P/2 := by
    exact Finset.card_image_le.trans (by simp)
  have olderWidth : older.card ≤ 220 := by
    calc
      older.card ≤ Fintype.card (PlacedHistory.Inventory movingMarks live) := by
        exact Finset.card_image_le.trans (by simp)
      _ = ∑ u ∈ live, movingMarks u := by
        unfold PlacedHistory.Inventory
        rw [Fintype.card_sigma]
        simp only [Fintype.card_fin]
        rw [Finset.sum_coe_sort]
      _ ≤ ∑ u ∈ Finset.Ico 99 n, movingMarks u := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.filter_subset _ _
        · exact fun _ _ _ => Nat.zero_le _
      _ ≤ 220 := ramp_marks_bound nhi
  have blockedWidth : blocked.card≤P/2+220 :=
    (Finset.card_union_le pins older).trans (Nat.add_le_add pinsWidth olderWidth)
  have payNat (i : ℕ) (pos : 0 < i) (small : i≤P) : (i : K) ≠ 0 :=
    natCast_ne_zero_of_paid_factorial paid pos small
  have pinDistinct : Function.Injective pin :=
    reflectedSite_injective_of_paid_casts 1 one_ne_zero (by have : 2*n+1≤P := scope; omega) payNat
  have pinMem (i : Fin (n-1)) : pin i∈blocked := by
    have bound : n-1≤P/2 := by have : 2*n+1≤P := scope; omega
    exact Finset.mem_union_left older
      (Finset.mem_image.mpr ⟨i.castLE bound,Finset.mem_univ _,rfl⟩)
  have clockPay (i : Fin (prep+high)) :
      (∑ t : Option Bool, if i∈bank t then rank t+1 else 0) + Fintype.card (Fin (prep+high)) +
        blocked.card < (Finset.univ : Finset K).card := by
    have mix : (∑ t : Option Bool, if i∈bank t then rank t+1 else 0) ≤ 3*107 := by
      calc
        _ ≤ ∑ _t : Option Bool, 107 := by
          apply Finset.sum_le_sum
          intro t _
          split
          · rcases t with _ | (_|_) <;> simp [rank] <;> omega
          · omega
        _ = 3*107 := by simp
    simp only [Fintype.card_fin,Finset.card_univ]
    have : 2*n+1≤P := scope
    omega
  have weightPay : (2*n+1)+2 < (Finset.univ : Finset K).card := by
    rw [Finset.card_univ]
    have : 2*n+1≤P := scope
    omega
  obtain ⟨x,avoid,gates,sites,w,nonzero,quad,_⟩ :=
    exists_paid_birth_coefficients_on_boxes (p:=2*n+1) bank rank bankPaid paid
      pin pinDistinct blocked pinMem (by simp [freshWidth]; omega)
      (fun _ => Finset.univ) Finset.univ clockPay weightPay
  have xinj : Function.Injective x := fun i j h => Sum.inr.inj
    (sites (show Sum.elim pin x (Sum.inr i) = Sum.elim pin x (Sum.inr j) from h))
  let e : ((Empty ⊕ Fin (prep+high)) ⊕ Fin (n-1)) ≃ Fin (n-1) ⊕ Fin (prep+high) :=
    (Equiv.sumCongr (Equiv.emptySum Empty (Fin (prep+high))) (Equiv.refl (Fin (n-1)))).trans
      (Equiv.sumComm (Fin (prep+high)) (Fin (n-1)))
  let c := Sum.elim pin x ∘ e
  let w' := w ∘ e
  have quad' (j : ℕ) (hj : j<2*n+1) :
      TwoOrderMomentTail.read w' c j 1 = 1 / ((j+1 : ℕ) : K) := by
    have sum := Fintype.sum_equiv e
      (fun i => w' i*c i^j) (fun i => w i*(Sum.elim pin x i)^j) (fun _ => rfl)
    exact (by simpa [TwoOrderMomentTail.read,TwoOrderMomentTail.row,dotProduct] using sum.trans (quad j hj))
  let prev := S.placed.birth m S.first (Nat.lt_succ_self m)
  have gradePrev : movingGrade m = n+k := by simp [movingGrade,n,k]; omega
  let donor : StageCohort S.A prev.clock (n+k) := gradePrev ▸ prev.rows
  let copy : StageCohort S.A (fun e : Empty => (e.elim : K)) (n+2) :=
    ⟨⟨Empty.elim,fun i => i.elim⟩,fun i => i.elim,fun i => i.elim⟩
  obtain ⟨B₀,baseSize,live₀⟩ := S.nextBanks.base
  obtain ⟨B₁,deepSize,live₁⟩ := S.nextBanks.deep
  have oldOrder : HasOrder (2*n-1) S.A S.b := by
    rw [show 2*n-1=2*m+1 by dsimp [n]; omega]
    exact S.order
  have paidOrder : ((2*n+1).factorial : K) ≠ 0 := by
    obtain ⟨a,ha⟩ := Nat.factorial_dvd_factorial (show 2*n+1≤P from scope)
    intro bad
    exact paid (by rw [ha,Nat.cast_mul,bad,zero_mul])
  have oldX : Function.Injective prev.clock := S.distinct m S.first (Nat.lt_succ_self m)
  have prevBase : MvPolynomial.eval prev.clock (sampleGramGate B₀ (n-1-1)) ≠ 0 := by
    rw [show n-1-1=m-1 by dsimp [n]]
    exact live₀
  have prevDeep : MvPolynomial.eval prev.clock (sampleGramGate B₁ (n-k-1)) ≠ 0 := by
    rw [show n-k-1=m-movingDepth m-1 by dsimp [n,k]; omega]
    exact live₁
  have rankPrep : rank none = n-(k+1)-1 := by
    dsimp [rank]
    omega
  have actualPrep : MvPolynomial.eval
      (fun i : Fin prep => c (Sum.inl (Sum.inr (i.castAdd high))))
      (sampleGramGate Finset.univ (n-(k+1)-1)) ≠ 0 := by
    change MvPolynomial.eval (x ∘ prepPlace) (sampleGramGate Finset.univ (n-(k+1)-1)) ≠ 0
    rw [← eval_sampleGramGate_image prepPlace Finset.univ, ← rankPrep]
    exact gates none
  obtain ⟨A,b,C,low,diag,good,keep,closed,loc⟩ :=
    donor.exists_paidJumpCopyLift copy id kpos nextSmall oldOrder paidOrder B₀ B₁ baseSize deepSize
      oldX.injOn oldX.injOn prevBase prevDeep
      1 one_ne_zero S.lower S.diagonal w' c rfl (fun i => nonzero (Sum.inl i)) quad'
      (fun i => i.elim) Finset.univ (by simp [prep]) (xinj.comp prepPlace.injective).injOn
      actualPrep
  have gradeNew : n+k+2 = movingGrade n := by simp [movingGrade,knew]
  let born : PlacedCohort A (Fin high) (movingGrade n) :=
    ⟨x ∘ highPlace,⟨C.stage,C.clock_eq,fun i t ht => C.pureAt i t (by rwa [gradeNew])⟩⟩
  have locBorn (i : Fin high) : born.rows.stage i =
      protectedChronologicalEquiv old (prep+high) (n-1) (Sum.inr (Sum.inl (highPlace i))) :=
    loc i
  let kept : CohortClosedPrefix S.A A := ⟨keep,closed⟩
  let placed := S.placed.append_protected kept born take highPlace locBorn
  have keepBirth (u : ℕ) (fu : 99≤u) (lu : u<n) :
      (placed.birth u fu (by omega)).clock = (S.placed.birth u fu lu).clock := by
    unfold placed PlacedHistory.append_protected
    rw [PlacedHistory.append_birth_of_lt _ _ _ _ fu lu]
    rfl
  have newBirth (fn : 99≤n) :
      (placed.birth n fn (Nat.lt_succ_self n)).clock = x ∘ markPlace := by
    unfold placed PlacedHistory.append_protected
    rw [PlacedHistory.append_birth_last _ _ _ _ fn]
    rfl
  have exactWidth : old+((prep+high)+(n-1)) = old+(2*n+2) := by omega
  rw [← exactWidth]
  refine ⟨⟨A,b,low,diag,good,by omega,placed,?_,?_,?_,?_⟩⟩
  · intro u fu lu
    by_cases earlier : u<n
    · rw [keepBirth u fu earlier]
      exact S.distinct u fu earlier
    · have eq : u=n := by omega
      subst u
      rw [newBirth]
      exact xinj.comp markPlace.injective
  · intro u v fu lu fv lv earlier liveBefore i j
    have upast : u<n := by omega
    rw [keepBirth u fu upast]
    by_cases vpast : v<n
    · rw [keepBirth v fv vpast]
      exact S.separated u v fu upast fv vpast earlier liveBefore i j
    · have eq : v=n := by omega
      subst v
      rw [newBirth]
      intro coincides
      apply (avoid (markPlace j)).2
      have isLive : u∈live := mem_eligibleCohorts.mpr ⟨fu,upast,liveBefore⟩
      have memOlder : (S.placed.birth u fu upast).clock i∈older :=
        Finset.mem_image.mpr ⟨⟨⟨u,isLive⟩,i⟩,Finset.mem_univ _,rfl⟩
      change (S.placed.birth u fu upast).clock i = x (markPlace j) at coincides
      rw [← coincides]
      exact Finset.mem_union_right pins memOlder
  · intro u fu lu i j
    by_cases earlier : u<n
    · rw [keepBirth u fu earlier]
      exact S.pins u fu earlier i j
    · have eq : u=n := by omega
      subst u
      rw [newBirth]
      intro eq
      change x (markPlace i) = reflectedSite 1 j at eq
      apply (avoid (markPlace i)).2
      rw [eq]
      exact Finset.mem_union_left older (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  · rw [newBirth]
    refine ⟨⟨base,countBase,?_⟩,⟨deep,?_,?_⟩⟩
    · rw [← eval_sampleGramGate_image markPlace base]; exact gates (some false)
    · rwa [knew]
    · rw [knew,← eval_sampleGramGate_image markPlace deep]; exact gates (some true)

/-- Exact widths on the no-copy ramp. A step appends all p+1 sites
of its degree-p reflecting rule and removes no virtual rows. -/
def movingRampWidth : ℕ → ℕ
  | 0 => 10001
  | j+1 => movingRampWidth j + (2*((99+j)+1)+2)

/-- The fully placed initial state and all seven real depth-increase
steps, with the ordinary rooted-tree order predicate at every width. -/
theorem exists_paidMovingRamp {K : Type*} [Field K] [Fintype K]
    (P j : ℕ) (ramp : j≤7) (scope : 2*(99+j)+1≤P) (wide : 5*P<Fintype.card K)
    (paid : (P.factorial : K) ≠ 0) :
    Nonempty (MovingState K P (99+j) (movingRampWidth j)) := by
  induction j with
  | zero => exact exists_paidMovingState99 P scope wide paid
  | succ j ih =>
    obtain ⟨S⟩ := ih (by omega) (by omega)
    exact S.exists_paidRampSucc (by omega) scope wide paid

/-- The ramp has reached the usual square-root depth and is ready
for the steady lifts, at actual width 11,457 and ordinary order at
least 213. It uses no assumption about an older tableau or clocks. -/
theorem exists_paidMovingState106 {K : Type*} [Field K] [Fintype K]
    (P : ℕ) (scope : 213≤P) (wide : 5*P<Fintype.card K) (paid : (P.factorial : K) ≠ 0) :
    Nonempty (MovingState K P 106 11457) :=
  exists_paidMovingRamp P 7 (by decide) scope wide paid

end RKResearch.Certified.SDIRKReusableCohorts
