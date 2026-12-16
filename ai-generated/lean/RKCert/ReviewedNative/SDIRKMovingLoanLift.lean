module

public import RKCert.ReviewedNative.SDIRKMovingAppend
public import RKCert.ReviewedNative.SDIRKSteadyCopyLift
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # One real moving-depth lift, using the actual old loan inventory -/

namespace RKResearch.Certified.SDIRKReusableCohorts

open NewtonTail ParametricNodalMoments PaidClockWeightSchedule
open scoped Matrix BigOperators

/-- At a depth increase all prep rows serve the upgraded mixed bank.
At a steady intake there are no prep rows. -/
def movingPrep (m : ℕ) : ℕ :=
  if movingDepth (m+1) = movingDepth m then 0 else 2*(movingDepth (m+1)+1)

def movingHigh (m : ℕ) : ℕ :=
  (m+1)+3-movingCopyDemand (m+1) (movingPrep m)-movingPrep m

/-- The actual increment counts only retained rows: preparation,
fresh high rows, and chronological reflected pivots. -/
def movingIncrement (m : ℕ) : ℕ := (movingPrep m+movingHigh m)+m

/-- Before the first loans the general construction retains all of
the reflecting rule's p+1 sites, including during the initial ramp. -/
theorem movingIncrement_early {m : ℕ} (started : 99≤m) (early : m+1<113) :
    movingIncrement m = 2*(m+1)+2 := by
  have budget : 14*movingDepth (m+1)≤m+1 := movingDepth_linearBudget (by omega)
  have prepCap : movingPrep m≤2*(movingDepth (m+1)+1) := by
    unfold movingPrep
    split <;> omega
  unfold movingIncrement movingHigh movingCopyDemand
  rw [ite_eq_left early, Nat.sub_zero]
  omega

set_option maxHeartbeats 1500000 in
/-- One fully realized borrowed moving-depth step within a finite search box. The active old
cohorts determine actual distinct copy clocks and a paid cardinality.
The birth chooses its own fresh clocks and quadrature, validates its
new banks, and uses the correct protected steady or jump fold. Every
surviving old physical row has its original clock and coordinate. -/
theorem MovingState.exists_paidMovingSucc_on_box_three {K : Type*} [Field K]
    {P m old : ℕ} (S : MovingState K P m old)
    (scope : 2*(m+1)+1≤P) (box : Finset K) (wide : 3*P<box.card) (paid : (P.factorial : K) ≠ 0) :
    Nonempty (MovingAppend S (movingIncrement m)) := by
  classical
  let n := m+1
  let d := movingDepth m
  let L := movingDepth n
  let k := d+1
  let prep := movingPrep m
  let q := movingCopyDemand n prep
  let high := movingHigh m
  have highEq : high=n+3-q-prep := rfl
  have nlo : 100≤n := by have := S.first; dsimp [n]; omega
  have depthMono : d≤L := movingDepth_mono (Nat.le_succ _)
  have depthStep : L≤d+1 := movingDepth_succ_le _
  have depthBudget : 14*L≤n := movingDepth_linearBudget nlo
  have markEq : movingMarks n=2*L+6 := by simp [movingMarks, show n≠99 by omega,L]
  have prepCap : prep≤2*(L+1) := by
    change (if L=d then 0 else 2*(L+1))≤2*(L+1)
    split <;> omega
  have enough : movingMarks n+prep≤n := by omega
  have available : q+movingMarks n+prep≤n := by
    dsimp only [q]
    unfold movingCopyDemand
    split <;> omega
  have freshCount : q+(prep+high)=n+3 := by omega
  let take : Fin (movingMarks n) ↪ Fin high := Fin.castLEEmb (by omega)
  let highPlace : Fin high ↪ Fin (prep+high) := Fin.natAddEmb prep
  let prepPlace := Fin.castAddEmb (n:=prep) high
  let markPlace := take.trans highPlace
  let basePlace : Fin 2 ↪ Fin (movingMarks n) := Fin.castLEEmb (by omega)
  let deepPlace : Fin (2*(L+1)) ↪ Fin (movingMarks n) := Fin.castLEEmb (by omega)
  let pre : Finset (Fin (prep+high)) := Finset.univ.image prepPlace
  let base : Finset (Fin (movingMarks n)) := Finset.univ.image basePlace
  let deep : Finset (Fin (movingMarks n)) := Finset.univ.image deepPlace
  let bank : Option Bool → Finset (Fin (prep+high)) :=
    fun t => match t with
    | none => pre
    | some false => base.image markPlace
    | some true => deep.image markPlace
  let rank : Option Bool → ℕ :=
    fun t => match t with
    | none => n-L-2
    | some false => n-1
    | some true => n-L-1
  have countPre : pre.card=prep := by
    simp [pre,Finset.card_image_of_injective _ prepPlace.injective]
  have countBase : base.card=2 := by
    simp [base,Finset.card_image_of_injective _ basePlace.injective]
  have countDeep : deep.card=2*(L+1) := by
    simp [deep,Finset.card_image_of_injective _ deepPlace.injective]
  have bankPaid (t : Option Bool) : (bank t).card+2*rank t+1≤P := by
    have HP : 2*n+1≤P := scope
    rcases t with _ | (_|_) <;>
      simp [bank,rank,countPre,countBase,countDeep,Finset.card_image_of_injective _ markPlace.injective]
      <;> omega
  obtain ⟨choose,loanInjective⟩ := S.exists_copy_selection prep
  let loan := S.liveCohort.restrict choose
  let pin : Fin (n-1) → K := reflectedSite 1
  let fixed : Fin (n-1) ⊕ Fin q → K := Sum.elim pin loan.clock
  let pins := (Finset.univ : Finset (Fin (P/2))).image (reflectedSite (1 : K))
  let older := (Finset.univ : Finset (MovingLiveLabels n)).image S.liveCohort.clock
  let blocked := pins ∪ older
  have pinsWidth : pins.card≤P/2 := by
    exact Finset.card_image_le.trans (by simp)
  have olderWidth : older.card≤n+6*L := calc
    older.card ≤ Fintype.card (MovingLiveLabels n) := by
      have h : older.card ≤ (Finset.univ : Finset (MovingLiveLabels n)).card :=
        Finset.card_image_le
      exact h.trans_eq Finset.card_univ
    _ = ∑ u ∈ eligibleCohorts movingDepth 99 n, movingMarks u := by
      unfold MovingLiveLabels PlacedHistory.Inventory
      rw [Fintype.card_sigma]
      simp only [Fintype.card_fin]
      rw [Finset.sum_coe_sort]
    _ ≤ n+6*L := moving_live_mark_budget (by omega)
  have blockedWidth : blocked.card≤P/2+(n+6*L) :=
    (Finset.card_union_le pins older).trans (Nat.add_le_add pinsWidth olderWidth)
  have payNat (i : ℕ) (pos : 0 < i) (small : i≤P) : (i : K) ≠ 0 :=
    natCast_ne_zero_of_paid_factorial paid pos small
  have pinDistinct : Function.Injective pin :=
    reflectedSite_injective_of_paid_casts 1 one_ne_zero (by have : 2*n+1≤P := scope; omega) payNat
  have pinCap : n-1≤P/2 := by have : 2*n+1≤P := scope; omega
  have fixedDistinct : Function.Injective fixed := by
    rintro (i|i) (j|j) same
    · exact congrArg Sum.inl (pinDistinct same)
    · exact (S.liveCohort_avoids_pin (choose j) (i.castLE pinCap) same.symm).elim
    · exact (S.liveCohort_avoids_pin (choose i) (j.castLE pinCap) same).elim
    · exact congrArg Sum.inr (loanInjective same)
  have fixedMem (i : Fin (n-1) ⊕ Fin q) : fixed i∈blocked := by
    rcases i with i|i
    · exact Finset.mem_union_left older
        (Finset.mem_image.mpr ⟨i.castLE pinCap,Finset.mem_univ _,rfl⟩)
    · exact Finset.mem_union_right pins
        (Finset.mem_image.mpr ⟨choose i,Finset.mem_univ _,rfl⟩)
  have separates (i : Fin (prep+high)) (U : Finset (Fin (movingMarks n))) :
      i∈pre → i∉U.image markPlace := by
    intro inPrep inMarks
    obtain ⟨j,_,atPrep⟩ := Finset.mem_image.mp inPrep
    obtain ⟨q,_,atMark⟩ := Finset.mem_image.mp inMarks
    have eq := congrArg Fin.val (atPrep.trans atMark.symm)
    change j.val = prep+(take q).val at eq
    have := j.isLt
    omega
  have clockPay (i : Fin (prep+high)) :
      (∑ t : Option Bool, if i∈bank t then rank t+1 else 0)+Fintype.card (Fin (prep+high))+
        blocked.card < box.card := by
    have mix : (∑ t : Option Bool, if i∈bank t then rank t+1 else 0)≤2*n := by
      rw [Fintype.sum_option,Fintype.sum_bool]
      by_cases inPrep : i∈pre
      · have noBase := separates i base inPrep
        have noDeep := separates i deep inPrep
        simp [bank,rank,inPrep,noBase,noDeep]
        omega
      · simp [bank,rank,inPrep]
        split <;> split <;> omega
    simp only [Fintype.card_fin]
    have scope' : 2*n+1≤P := scope
    have smallLive : 6*L+1≤n := by omega
    omega
  have weightPay : (2*n+1)+2 < box.card := by
    have : 2*n+1≤P := scope
    omega
  obtain ⟨x,avoid,gates,sites,w,nonzero,quad,_⟩ :=
    exists_paid_birth_coefficients_on_boxes (p:=2*n+1) bank rank bankPaid paid
      fixed fixedDistinct blocked fixedMem (by simp; omega)
      (fun _ => box) box clockPay weightPay
  have xinj : Function.Injective x := fun i j h => Sum.inr.inj
    (sites (show Sum.elim fixed x (Sum.inr i) = Sum.elim fixed x (Sum.inr j) from h))
  let e : ((Fin q ⊕ Fin (prep+high)) ⊕ Fin (n-1)) ≃
      ((Fin (n-1) ⊕ Fin q) ⊕ Fin (prep+high)) :=
    (Equiv.sumComm (Fin q ⊕ Fin (prep+high)) (Fin (n-1))).trans
      (Equiv.sumAssoc (Fin (n-1)) (Fin q) (Fin (prep+high))).symm
  let c := Sum.elim fixed x ∘ e
  let w' := w ∘ e
  have quad' (j : ℕ) (hj : j<2*n+1) :
      TwoOrderMomentTail.read w' c j 1 = 1/((j+1 : ℕ) : K) := by
    have sum := Fintype.sum_equiv e
      (fun i => w' i*c i^j) (fun i => w i*(Sum.elim fixed x i)^j) (fun _ => rfl)
    exact (by simpa [TwoOrderMomentTail.read,TwoOrderMomentTail.row,dotProduct] using
      sum.trans (quad j hj))
  let prev := S.placed.birth m S.first (Nat.lt_succ_self m)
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
    rw [show n-k-1=m-d-1 by dsimp [n,k]; omega]
    exact live₁
  have folded :
      ∃ (A : Matrix (Fin (old+((prep+high)+(n-1)))) (Fin (old+((prep+high)+(n-1)))) K)
        (b : Fin (old+((prep+high)+(n-1))) → K)
        (C : StageCohort A (x ∘ highPlace) (movingGrade n)),
        A.IsLowerTriangular ∧ (∀ i, A i i=1) ∧ HasOrder (2*n+1) A b ∧
        CohortClosedPrefix S.A A ∧
        ∀ i, C.stage i = protectedChronologicalEquiv old (prep+high) (n-1)
          (Sum.inr (Sum.inl (highPlace i))) := by
    by_cases steady : L=d
    · have gradePrev : movingGrade m=n+L+1 := by
        rw [steady]; dsimp [movingGrade,n,d]; omega
      let donor : StageCohort S.A prev.clock (n+L+1) := gradePrev ▸ prev.rows
      have count : B₁.card=2*(L+1) := by rwa [steady]
      have gate : MvPolynomial.eval prev.clock (sampleGramGate B₁ (n-(L+1)-1)) ≠ 0 := by
        rw [steady]
        exact prevDeep
      obtain ⟨A,b,C,low,diag,good,keep,closed,loc⟩ :=
        donor.exists_paidSteadyCopyLift loan.rows id (by omega) oldOrder paidOrder B₀ B₁
          baseSize count oldX.injOn oldX.injOn prevBase gate
          1 one_ne_zero S.lower S.diagonal w' c rfl (fun i => nonzero (Sum.inl (Sum.inl i)))
          quad' (fun _ => rfl)
      let C' : StageCohort A (x ∘ highPlace) (movingGrade n) :=
        ⟨highPlace.trans C.stage,fun i => C.clock_eq (highPlace i),fun i => C.pureAt (highPlace i)⟩
      exact ⟨A,b,C',low,diag,good,⟨keep,closed⟩,fun i => loc (highPlace i)⟩
    · have rise : L=k := by dsimp [k]; omega
      have gradePrev : movingGrade m=n+k := by dsimp [movingGrade,n,k,d]; omega
      let donor : StageCohort S.A prev.clock (n+k) := gradePrev ▸ prev.rows
      have prepEq : prep=2*(k+1) := by
        change (if L=d then 0 else 2*(L+1)) = _
        rw [ite_eq_right steady,rise]
      have prepRank : rank none = n-(k+1)-1 := by dsimp [rank]; rw [rise]; omega
      have prepGate : MvPolynomial.eval
          (fun i : Fin prep => c (Sum.inl (Sum.inr (i.castAdd high))))
          (sampleGramGate Finset.univ (n-(k+1)-1)) ≠ 0 := by
        change MvPolynomial.eval (x ∘ prepPlace) (sampleGramGate Finset.univ (n-(k+1)-1)) ≠ 0
        rw [← eval_sampleGramGate_image prepPlace Finset.univ,← prepRank]
        exact gates none
      obtain ⟨A,b,C,low,diag,good,keep,closed,loc⟩ :=
        donor.exists_paidJumpCopyLift loan.rows id (by dsimp [k]; omega) (by omega)
          oldOrder paidOrder B₀ B₁ baseSize deepSize oldX.injOn oldX.injOn prevBase prevDeep
          1 one_ne_zero S.lower S.diagonal w' c rfl (fun i => nonzero (Sum.inl (Sum.inl i)))
          quad' (fun _ => rfl) Finset.univ (by simp [prepEq])
          (xinj.comp prepPlace.injective).injOn prepGate
      have gradeNew : movingGrade n=n+k+2 := by unfold movingGrade; change n+L+2=_; rw [rise]
      let C' : StageCohort A (x ∘ highPlace) (movingGrade n) :=
        ⟨C.stage,C.clock_eq,fun i t h => C.pureAt i t (by rwa [← gradeNew])⟩
      exact ⟨A,b,C',low,diag,good,⟨keep,closed⟩,loc⟩
  obtain ⟨A,b,C,lower,diag,ord,keep,loc⟩ := folded
  let born : PlacedCohort A (Fin high) (movingGrade n) := ⟨x ∘ highPlace,C⟩
  have freshOld (i : MovingLiveLabels n) (j : Fin (movingMarks n)) :
      S.liveCohort.clock i ≠ born.clock (take j) := by
    intro same
    apply (avoid (markPlace j)).2
    change S.liveCohort.clock i = x (markPlace j) at same
    rw [← same]
    exact Finset.mem_union_right pins (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have freshPins (i : Fin (movingMarks n)) (j : Fin (P/2)) :
      born.clock (take i) ≠ reflectedSite 1 j := by
    intro same
    apply (avoid (markPlace i)).2
    change x (markPlace i) = reflectedSite 1 j at same
    rw [same]
    exact Finset.mem_union_left older (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  have receipts : NextCohortBanks (born.clock ∘ take) n L := by
    change NextCohortBanks (x ∘ markPlace) n L
    refine ⟨⟨base,countBase,?_⟩,⟨deep,countDeep,?_⟩⟩
    · rw [← eval_sampleGramGate_image markPlace base]
      exact gates (some false)
    · rw [← eval_sampleGramGate_image markPlace deep]
      exact gates (some true)
  exact ⟨S.protectedAppend b lower diag ord keep born take highPlace loc
    (xinj.comp markPlace.injective) freshOld freshPins receipts⟩

/-- The previous box interface keeps its original size guard. -/
theorem MovingState.exists_paidMovingSucc_on_box {K : Type*} [Field K]
    {P m old : ℕ} (S : MovingState K P m old)
    (scope : 2*(m+1)+1≤P) (box : Finset K) (wide : 5*P<box.card) (paid : (P.factorial : K) ≠ 0) :
    Nonempty (MovingAppend S (movingIncrement m)) :=
  S.exists_paidMovingSucc_on_box_three scope box (by omega) paid

/-- Width after the initial marked birth and j further actual moving
steps, including every reflected pivot and every retained fresh row. -/
def movingWidth : ℕ → ℕ
  | 0 => 10001
  | j+1 => movingWidth j + movingIncrement (99+j)

/-- Induct over the actual paid moving-depth construction. The scalar
gates, old pure cohorts and loan choices are obtained in each step
rather than assumed as part of the input. -/
theorem exists_paidMovingState_on_box_three {K : Type*} [Field K] (P j : ℕ)
    (scope : 2*(99+j)+1≤P) (box : Finset K) (wide : 3*P<box.card) (paid : (P.factorial : K) ≠ 0) :
    Nonempty (MovingState K P (99+j) (movingWidth j)) := by
  induction j with
  | zero => exact exists_paidMovingState99_on_box_three P scope box wide paid
  | succ j ih =>
    obtain ⟨S⟩ := ih (by omega)
    obtain ⟨next⟩ := S.exists_paidMovingSucc_on_box_three scope box wide paid
    exact ⟨next.after⟩

/-- The previous box interface keeps its original size guard. -/
theorem exists_paidMovingState_on_box {K : Type*} [Field K] (P j : ℕ)
    (scope : 2*(99+j)+1≤P) (box : Finset K) (wide : 5*P<box.card) (paid : (P.factorial : K) ≠ 0) :
    Nonempty (MovingState K P (99+j) (movingWidth j)) :=
  exists_paidMovingState_on_box_three P j scope box (by omega) paid

/-- The original finite-field lift takes the whole field for its search box. -/
theorem MovingState.exists_paidMovingSucc {K : Type*} [Field K] [Fintype K]
    {P m old : ℕ} (S : MovingState K P m old)
    (scope : 2*(m+1)+1≤P) (wide : 5*P<Fintype.card K) (paid : (P.factorial : K) ≠ 0) :
    Nonempty (MovingAppend S (movingIncrement m)) :=
  S.exists_paidMovingSucc_on_box scope Finset.univ (by simpa only [Finset.card_univ] using wide) paid

/-- The original finite-field induction uses the whole field for its search box. -/
theorem exists_paidMovingState {K : Type*} [Field K] [Fintype K] (P j : ℕ)
    (scope : 2*(99+j)+1≤P) (wide : 5*P<Fintype.card K) (paid : (P.factorial : K) ≠ 0) :
    Nonempty (MovingState K P (99+j) (movingWidth j)) :=
  exists_paidMovingState_on_box P j scope Finset.univ (by simpa only [Finset.card_univ] using wide) paid

end RKResearch.Certified.SDIRKReusableCohorts
