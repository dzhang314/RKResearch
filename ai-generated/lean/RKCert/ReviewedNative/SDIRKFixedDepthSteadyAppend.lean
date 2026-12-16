module

public import RKCert.ReviewedNative.SDIRKFixedDepthTwoPassClocks
public import RKCert.ReviewedNative.SDIRKSteadyCopyLift

@[expose] public section

/-! # One actual fixed-depth steady lift of placed clock roles -/

namespace RKResearch.Certified.SDIRKReusableCohorts

open NewtonTail ParametricNodalMoments PaidClockWeightSchedule
open scoped Matrix

variable {K : Type*} [Field K]

/-- The literal additional width retains all real fresh labels and
reflected pivots, with no virtual copy row. -/
def fixedDepthExtra (L n : ℕ) : ℕ :=
  (fixedDepthCopyMarks L n+fixedDepthNoncopySlots L n)+(n-1)

/-- The outcome of a shared protected fold fed by both chosen clock
roles. Each actual new clock keeps its chosen value and physical slot. -/
structure FixedDepthSteadyAppend {old L n : ℕ} {A : Matrix (Fin old) (Fin old) K}
    (H : PlacedHistory A (fixedDepthIndex L) n (fixedDepthCopyMarks L) (fun m => m+L+2))
    (c : Fin (fixedDepthCopyMarks L n) → K) (x : Fin (fixedDepthNoncopySlots L n) → K) where
  A' : Matrix (Fin (old+fixedDepthExtra L n)) (Fin (old+fixedDepthExtra L n)) K
  b' : Fin (old+fixedDepthExtra L n) → K
  lower : A'.IsLowerTriangular
  diagonal : ∀ i, A' i i=1
  order : HasOrder (2*n+1) A' b'
  closed : CohortClosedPrefix A A'
  copy : StageCohort A' c (n+L+2)
  noncopy : StageCohort A' x (n+L+2)
  copyPosition : ∀ i, (copy.stage i).val=old+i.val
  noncopyPosition : ∀ i, (noncopy.stage i).val=old+fixedDepthCopyMarks L n+i.val
  nextBanks : NextCohortBanks x n L

/-- The actual new copy cohort extends the existing history by a
closed append. All earlier stages retain their old index and clock. -/
def FixedDepthSteadyAppend.copyHistory {old L n : ℕ} {A : Matrix (Fin old) (Fin old) K}
    {H : PlacedHistory A (fixedDepthIndex L) n (fixedDepthCopyMarks L) (fun m => m+L+2)}
    {c : Fin (fixedDepthCopyMarks L n) → K} {x : Fin (fixedDepthNoncopySlots L n) → K}
    (T : FixedDepthSteadyAppend H c x) :
    PlacedHistory T.A' (fixedDepthIndex L) (n+1) (fixedDepthCopyMarks L) (fun m => m+L+2) :=
  H.append T.closed ⟨c,T.copy⟩ (fun i => by
    change old≤(T.copy.stage i).val
    rw [T.copyPosition]
    omega)

set_option maxHeartbeats 1500000 in
/-- Consume the actual old decoder banks, loans and both new clock
choices. The current copy clocks avoid the old loans by certified
older ordinal membership. Distinctness among loans and separation
from noncopy clocks/pins are receipts for the actual old selections;
they are not inferred from distinct physical rows. -/
theorem PlacedHistory.exists_paid_fixedDepthSteadyAppend {P L N n old extra h : ℕ}
    {A : Matrix (Fin old) (Fin old) K} {b : Fin old → K}
    (H : PlacedHistory A (fixedDepthIndex L) n (fixedDepthCopyMarks L) (fun m => m+L+2))
    (big : 10≤L) (started : fixedDepthIndex L<n) (bound : n≤N) (within : 2*N+1≤P)
    (paid : (P.factorial : K)≠0) (lower : A.IsLowerTriangular) (diagonal : ∀ i, A i i=1)
    (hold : HasOrder (2*n-1) A b)
    (prior : PlacedCohort A (Fin h) (n+L+1))
    (priorDistinct : Function.Injective prior.clock) (priorBanks : NextCohortBanks prior.clock (n-1) L)
    {E : FixedDepthEntry K P L extra} {box : Finset K} (wide : 2*N+1+5*(L*L)<box.card)
    {oldClock : Fin (fixedDepthCopyTotal L n) → K}
    {noncopy : ∀ m, Fin (fixedDepthNoncopySlots L m) → K}
    (freshCopy : FixedDepthCopyClocks L n N box oldClock noncopy)
    (freshNoncopy : FixedDepthNoncopyClocks E N n box) (sameNoncopy : noncopy n=freshNoncopy.clock)
    {cutStart : fixedDepthIndex L≤fixedDepthLoanCut L n}
    (loan : H.YoungestLoans (fixedDepthLoanCut L n) (fixedDepthCopyDemand L n) (n+2) cutStart)
    (own : ∀ i, ∃ j : Fin (fixedDepthCopyTotal L n),
      j.val=PlacedHistory.loanOffset (fixedDepthCopyMarks L) (fixedDepthIndex L) (loan.pick i).1.val+
          (loan.pick i).2.val ∧
        j.val∈fixedDepthLoanOrdinals L n ∧ loan.actual.clock i=oldClock j)
    (loanDistinct : Function.Injective loan.actual.clock)
    (loanOffPins : ∀ i (j : Fin N), loan.actual.clock i≠reflectedSite 1 j)
    (loanOffNoncopy : ∀ i j, freshNoncopy.clock j≠loan.actual.clock i) :
    Nonempty (FixedDepthSteadyAppend H freshCopy.clock freshNoncopy.clock) := by
  classical
  let a := fixedDepthCopyMarks L n
  let k := fixedDepthNoncopySlots L n
  let f := a+k
  let t := fixedDepthCopyDemand L n
  have part : t+f=n+3 := fixedDepthFresh_partition big started.le
  have cap : n-1≤N := by omega
  have long : L+1<n := by
    have sq := Nat.mul_le_mul_right L big
    unfold fixedDepthIndex at started
    omega
  have paidHere : ((2*n+1).factorial : K)≠0 := by
    obtain ⟨c,cEq⟩ := Nat.factorial_dvd_factorial (show 2*n+1≤P by omega)
    intro zero
    exact paid (by rw [cEq,Nat.cast_mul,zero,zero_mul])
  let pin : Fin (n-1) → K := reflectedSite 1
  have pinDistinct : Function.Injective pin :=
    reflectedSite_injective_of_paid_casts 1 one_ne_zero (by omega)
      (fun _ pos small => natCast_ne_zero_of_paid_factorial paidHere pos small)
  let fixed : Fin (n-1) ⊕ Fin t → K := Sum.elim pin loan.actual.clock
  have fixedDistinct : Function.Injective fixed := by
    rintro (i|i) (j|j) eq
    · exact congrArg Sum.inl (pinDistinct eq)
    · exact (loanOffPins j (i.castLE cap) eq.symm).elim
    · exact (loanOffPins i (j.castLE cap) eq).elim
    · exact congrArg Sum.inr (loanDistinct eq)
  let eFresh : Fin a ⊕ Fin k ≃ Fin f := finSumFinEquiv
  let x : Fin f → K := Sum.elim freshCopy.clock freshNoncopy.clock ∘ eFresh.symm
  have separateRoles (i : Fin a) (j : Fin k) : freshCopy.clock i≠freshNoncopy.clock j := by
    have avoid := freshCopy.offCurrent i j
    rwa [sameNoncopy] at avoid
  have xDistinct : Function.Injective x := by
    apply Function.Injective.comp _ eFresh.symm.injective
    rintro (i|i) (j|j) eq
    · exact congrArg Sum.inl (freshCopy.distinct eq)
    · exact (separateRoles i j eq).elim
    · exact (separateRoles j i eq.symm).elim
    · exact congrArg Sum.inr (freshNoncopy.distinct eq)
  have separated (i : Fin (n-1) ⊕ Fin t) (j : Fin f) : x j≠fixed i := by
    obtain ⟨j,rfl⟩ := eFresh.surjective j
    dsimp only [x,Function.comp_apply]
    rw [eFresh.symm_apply_apply]
    rcases i with i|i <;> rcases j with j|j
    · exact freshCopy.offPins j (i.castLE cap)
    · exact freshNoncopy.offPins j (i.castLE cap)
    · obtain ⟨v,_,mem,same⟩ := own i
      change freshCopy.clock j≠loan.actual.clock i
      rw [same]
      exact freshCopy.offEarlier j v (fixedDepthEarlierCopy_mem_of_later big le_rfl v.isLt mem)
    · exact loanOffNoncopy i j
  have count : Fintype.card ((Fin (n-1) ⊕ Fin t) ⊕ Fin f)=2*n+1+1 := by
    simp only [Fintype.card_sum,Fintype.card_fin]
    omega
  have weightPay : (Finset.univ : Finset ((Fin (n-1) ⊕ Fin t) ⊕ Fin f)).card+1<box.card := by
    rw [Finset.card_univ,count]
    have sq := Nat.mul_le_mul big big
    omega
  obtain ⟨_,weight,live,moment,_⟩ :=
    exists_paid_chosen_birth_weights_on_box fixed x fixedDistinct xDistinct separated count
      Finset.univ box weightPay
  let e : ((Fin t ⊕ Fin f) ⊕ Fin (n-1)) ≃ ((Fin (n-1) ⊕ Fin t) ⊕ Fin f) :=
    (Equiv.sumComm (Fin t ⊕ Fin f) (Fin (n-1))).trans
      (Equiv.sumAssoc (Fin (n-1)) (Fin t) (Fin f)).symm
  let w := weight ∘ e
  let c := Sum.elim fixed x ∘ e
  have exactMoments (j : ℕ) (hj : j<2*n+1) :
      TwoOrderMomentTail.read w c j 1=1/((j+1 : ℕ) : K) := by
    have sum := Fintype.sum_equiv e
      (fun i => w i*c i^j) (fun i => weight i*(Sum.elim fixed x i)^j) (fun _ => rfl)
    exact (by simpa [TwoOrderMomentTail.read,TwoOrderMomentTail.row,dotProduct] using sum.trans (moment j hj))
  obtain ⟨base,baseSize,baseGate⟩ := priorBanks.base
  obtain ⟨deep,deepSize,deepGate⟩ := priorBanks.deep
  have gate : MvPolynomial.eval prior.clock (sampleGramGate deep (n-(L+1)-1))≠0 := by
    rw [show n-(L+1)-1=(n-1)-L-1 by omega]
    exact deepGate
  obtain ⟨B,bB,born,lowerB,diagB,orderB,oldSame,oldClosed,bornAt⟩ :=
    prior.rows.exists_paidSteadyCopyLift loan.actual.rows id long hold paidHere base deep
      baseSize deepSize priorDistinct.injOn priorDistinct.injOn baseGate gate 1 one_ne_zero
      lower diagonal w c rfl (fun i => live (Sum.inl (Sum.inl i)) (Finset.mem_univ _))
      exactMoments (fun _ => rfl)
  let copyAt : Fin a ↪ Fin f := Fin.castAddEmb k
  let sampleAt : Fin k ↪ Fin f := Fin.natAddEmb a
  have chosenCopy (i : Fin a) : x (copyAt i)=freshCopy.clock i := by
    change (Sum.elim freshCopy.clock freshNoncopy.clock) (eFresh.symm (eFresh (Sum.inl i)))=_
    rw [eFresh.symm_apply_apply]
    rfl
  have chosenNoncopy (i : Fin k) : x (sampleAt i)=freshNoncopy.clock i := by
    change (Sum.elim freshCopy.clock freshNoncopy.clock) (eFresh.symm (eFresh (Sum.inr i)))=_
    rw [eFresh.symm_apply_apply]
    rfl
  let copy : StageCohort B freshCopy.clock (n+L+2) :=
    ⟨copyAt.trans born.stage,fun i => (born.clock_eq (copyAt i)).trans (chosenCopy i),
      fun i => born.pureAt (copyAt i)⟩
  let samples : StageCohort B freshNoncopy.clock (n+L+2) :=
    ⟨sampleAt.trans born.stage,fun i => (born.clock_eq (sampleAt i)).trans (chosenNoncopy i),
      fun i => born.pureAt (sampleAt i)⟩
  refine ⟨⟨B,bB,lowerB,diagB,orderB,⟨oldSame,oldClosed⟩,copy,samples,?_,?_,freshNoncopy.banks⟩⟩
  · intro i
    change (born.stage (copyAt i)).val=old+i.val
    rw [bornAt]
    rfl
  · intro i
    change (born.stage (sampleAt i)).val=old+a+i.val
    rw [bornAt]
    change old+(a+i.val)=old+a+i.val
    omega


set_option maxHeartbeats 1500000 in
/-- An actual first post-entry warmup lift. The two old sample banks
come from the physical entry's right role. Current and future noncopy
clocks are chosen before the new copy-only clocks. There are no old
loans yet, so there is no loan separation or identification hypothesis. -/
theorem FixedDepthEntry.exists_paidFirstWarmupAppend {P L extra N : ℕ}
    (E : FixedDepthEntry K P L extra) (big : 10≤L) (run : fixedDepthFirstLoan L≤N)
    (within : 2*N+1≤P) (paid : (P.factorial : K)≠0)
    (box : Finset K) (wide : 2*N+1+5*(L*L)<box.card) :
    ∃ (c : Fin (fixedDepthCopyMarks L (fixedDepthIndex L+1)) → K)
      (x : Fin (fixedDepthNoncopySlots L (fixedDepthIndex L+1)) → K),
      Nonempty (FixedDepthSteadyAppend (E.copyHistory big) c x) := by
  classical
  let m := fixedDepthIndex L
  let n := m+1
  have next : m<n := Nat.lt_succ_self _
  have warm : n<fixedDepthFirstLoan L := by
    change m+1 < m+(L-1)
    omega
  have bound : n≤N := warm.le.trans run
  let bank (i : ℕ) (valid : m < i ∧ i≤N) :=
    Classical.choice (E.exists_noncopyClocks_on_box big valid.1 valid.2 within paid box wide)
  let allNoncopy (i : ℕ) : Fin (fixedDepthNoncopySlots L i) → K :=
    if valid : m < i ∧ i≤N then (bank i valid).clock else fun _ => 0
  let freshNoncopy := bank n ⟨next,bound⟩
  have same : allNoncopy n=freshNoncopy.clock := by
    unfold allNoncopy
    rw [dite_eq_left (show m<n ∧ n≤N from ⟨next,bound⟩)]
  have total : fixedDepthCopyTotal L n=2*L+3 := by
    unfold fixedDepthCopyTotal PlacedHistory.loanOffset
    change ∑ i ∈ Finset.Ico m (m+1), fixedDepthCopyMarks L i = _
    rw [Nat.Ico_succ_singleton,Finset.sum_singleton,fixedDepthCopyMarks_entry big]
  let oldClock (i : Fin (fixedDepthCopyTotal L n)) := E.cohort.clock (Sum.inl (i.cast total))
  obtain ⟨freshCopy⟩ :=
    exists_fixedDepthCopyClocks_on_box big next.le bound run paid box wide oldClock allNoncopy
  let e : Fin 2 ⊕ Fin (2*(L+1)) ≃ Fin (2+2*(L+1)) := finSumFinEquiv
  let place : Fin (2+2*(L+1)) ↪ FixedDepthEntryLabel L :=
    e.symm.toEmbedding.trans ⟨Sum.inr,fun _ _ eq => Sum.inr.inj eq⟩
  let C := E.cohort.restrict place
  let prior : PlacedCohort E.A (Fin (2+2*(L+1))) (n+L+1) :=
    ⟨C.clock,⟨C.rows.stage,C.rows.clock_eq,fun i t ht =>
      C.rows.pureAt i t (by dsimp [n,m] at ht; omega)⟩⟩
  have prevInjective : Function.Injective prior.clock := E.distinct.comp place.injective
  let basePlace : Fin 2 ↪ Fin (2+2*(L+1)) := Fin.castAddEmb (2*(L+1))
  let deepPlace : Fin (2*(L+1)) ↪ Fin (2+2*(L+1)) := Fin.natAddEmb 2
  have baseRead : prior.clock ∘ basePlace = (fun i => E.cohort.clock (Sum.inr (Sum.inl i))) := by
    funext i
    change E.cohort.clock (Sum.inr (e.symm (e (Sum.inl i))))=_
    rw [e.symm_apply_apply]
  have deepRead : prior.clock ∘ deepPlace = (fun i => E.cohort.clock (Sum.inr (Sum.inr i))) := by
    funext i
    change E.cohort.clock (Sum.inr (e.symm (e (Sum.inr i))))=_
    rw [e.symm_apply_apply]
  have priorBanks : NextCohortBanks prior.clock (n-1) L := by
    refine ⟨⟨Finset.univ.image basePlace,by simp [Finset.card_image_of_injective _ basePlace.injective],?_⟩,
      ⟨Finset.univ.image deepPlace,by simp [Finset.card_image_of_injective _ deepPlace.injective],?_⟩⟩
    · rw [eval_sampleGramGate_image,baseRead,show n-1=m from rfl]
      exact E.base
    · rw [eval_sampleGramGate_image,deepRead,show n-1=m from rfl]
      exact E.deep
  have hold : HasOrder (2*n-1) E.A E.b := by
    rw [show 2*n-1=2*m+1 by dsimp [n]; omega]
    exact E.order
  let H := E.copyHistory big
  obtain ⟨cut,loan,_⟩ := H.exists_fixedDepth_loans big next.le
  have emptyLoan (i : Fin (fixedDepthCopyDemand L n)) : False := by
    have lt := i.isLt
    simp [fixedDepthCopyDemand,warm] at lt
  exact ⟨freshCopy.clock,freshNoncopy.clock,
    H.exists_paid_fixedDepthSteadyAppend big next bound within paid E.lower E.diagonal
      hold prior prevInjective priorBanks wide freshCopy freshNoncopy same loan
      (fun i => (emptyLoan i).elim) (fun {i} _ => (emptyLoan i).elim)
      (fun i _ => (emptyLoan i).elim) (fun i _ => (emptyLoan i).elim)⟩

end RKResearch.Certified.SDIRKReusableCohorts
