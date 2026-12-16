module

public import RKCert.ReviewedNative.SDIRKFixedDepthLoans
public import RKCert.ReviewedNative.ClockBirthStep
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Finite clock boxes for fixed-depth copy and noncopy births -/

namespace RKResearch.Certified.SDIRKReusableCohorts

open NewtonTail ParametricNodalMoments PaidClockWeightSchedule
open scoped Matrix BigOperators

/-- The fresh noncopy labels include both disjoint sample banks and all
unmarked fresh labels. They are not used in a later scalar quadrature. -/
def fixedDepthNoncopySlots (L n : ℕ) : ℕ :=
  n+3-(fixedDepthCopyDemand L n+fixedDepthCopyMarks L n)

theorem fixedDepthFresh_partition {L n : ℕ} (big : 10≤L) (start : fixedDepthIndex L≤n) :
    fixedDepthCopyDemand L n+
      (fixedDepthCopyMarks L n+fixedDepthNoncopySlots L n)=n+3 := by
  have room := fixedDepthCopyDemand_add_marks_le big start
  unfold fixedDepthNoncopySlots
  omega

private theorem noncopy_sample_le {L n : ℕ} (big : 10≤L) (start : fixedDepthIndex L≤n) :
    fixedDepthSampleMarks L≤fixedDepthNoncopySlots L n := by
  have room := fixedDepthCopyDemand_add_marks_le big start
  unfold fixedDepthNoncopySlots
  omega

private theorem noncopy_steady {L n : ℕ} (big : 10≤L) (steady : fixedDepthFirstLoan L≤n) :
    fixedDepthNoncopySlots L n=fixedDepthSampleMarks L+3 := by
  have count := fixedDepthFresh_eq_of_steady big steady
  unfold fixedDepthNoncopySlots
  omega

/-- The relevant final reflected pins are the first N at diagonal one. -/
private noncomputable def fixedDepthPins {K : Type*} [Field K] [DecidableEq K]
    (N : ℕ) : Finset K :=
  (Finset.univ : Finset (Fin N)).image (reflectedSite (1 : K))

private theorem card_pins_le {K : Type*} [Field K] [DecidableEq K] (N : ℕ) :
    (fixedDepthPins (K:=K) N).card≤N :=
  Finset.card_image_le.trans (by simp)

private theorem reflected_mem_pins {K : Type*} [Field K] [DecidableEq K] {N : ℕ} (i : Fin N) :
    reflectedSite (1 : K) i ∈ fixedDepthPins N :=
  Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

variable {K : Type*} [Field K]

/-- Phase B owns no copies. It pays two future decoder banks on
same-birth clocks and avoids the previously fixed entry copy clocks,
as well as all fixed pivot labels needed by this target. -/
structure FixedDepthNoncopyClocks {P L extra : ℕ} (E : FixedDepthEntry K P L extra)
    (N n : ℕ) (box : Finset K) where
  clock : Fin (fixedDepthNoncopySlots L n) → K
  mem : ∀ i, clock i∈box
  distinct : Function.Injective clock
  offPins : ∀ i (j : Fin N), clock i≠reflectedSite 1 j
  offEntry : ∀ i (j : Fin (2*L+3)), clock i≠E.cohort.clock (Sum.inl j)
  banksDisjoint : ∃ base deep : Finset (Fin (fixedDepthNoncopySlots L n)),
    Disjoint base deep ∧
      (base.card=2 ∧ MvPolynomial.eval clock (sampleGramGate base (n-1))≠0) ∧
      (deep.card=2*(L+1) ∧ MvPolynomial.eval clock (sampleGramGate deep (n-L-1))≠0)

/-- The paid, disjoint noncopy banks supply the old-decoder interface
of the existing steady lifted tableau. -/
theorem FixedDepthNoncopyClocks.banks {P L extra N n : ℕ}
    {E : FixedDepthEntry K P L extra} {box : Finset K}
    (B : FixedDepthNoncopyClocks E N n box) : NextCohortBanks B.clock n L := by
  obtain ⟨base,deep,_,basePaid,deepPaid⟩ := B.banksDisjoint
  exact ⟨⟨base,basePaid⟩,⟨deep,deepPaid⟩⟩

/-- Choose the noncopy clocks of any later birth. Only these fresh
labels enter the disjoint mixed determinants. Phase A clocks of other
later births have not been chosen and are not needed in this solve. -/
theorem FixedDepthEntry.exists_noncopyClocks_on_box {P L extra N n : ℕ}
    (E : FixedDepthEntry K P L extra) (big : 10≤L) (later : fixedDepthIndex L<n)
    (bound : n≤N) (within : 2*N+1≤P) (paid : (P.factorial : K)≠0)
    (box : Finset K) (wide : 2*N+1+5*(L*L)<box.card) :
    Nonempty (FixedDepthNoncopyClocks E N n box) := by
  classical
  let f := fixedDepthNoncopySlots L n
  have shape : 2+2*(L+1)≤f := noncopy_sample_le big later.le
  have long : L+1≤n := by
    have sq := Nat.mul_le_mul_right L big
    unfold fixedDepthIndex at later
    omega
  let basePlace : Fin 2 ↪ Fin f := Fin.castLEEmb (by omega)
  let deepPlace : Fin (2*(L+1)) ↪ Fin f :=
    (Fin.natAddEmb 2).trans (Fin.castLEEmb shape)
  let base : Finset (Fin f) := Finset.univ.image basePlace
  let deep : Finset (Fin f) := Finset.univ.image deepPlace
  let bank (t : Bool) : Finset (Fin f) := if t then deep else base
  let rank (t : Bool) : ℕ := if t then n-L-1 else n-1
  have countBase : base.card=2 := by simp [base,Finset.card_image_of_injective _ basePlace.injective]
  have countDeep : deep.card=2*(L+1) := by
    simp [deep,Finset.card_image_of_injective _ deepPlace.injective]
  have apart (i : Fin f) (inBase : i∈base) (inDeep : i∈deep) : False := by
    obtain ⟨j,_,eqBase⟩ := Finset.mem_image.mp inBase
    obtain ⟨k,_,eqDeep⟩ := Finset.mem_image.mp inDeep
    have same := congrArg Fin.val (eqBase.trans eqDeep.symm)
    change j.val=2+k.val at same
    have lt := j.isLt
    omega
  have paidBanks (t : Bool) : (bank t).card+2*rank t+1≤P := by
    cases t <;> simp [bank,rank,countBase,countDeep] <;> omega
  let entry := (Finset.univ : Finset (Fin (2*L+3))).image
    (fun j => E.cohort.clock (Sum.inl j))
  let blocked := fixedDepthPins N ∪ entry
  have entryCap : entry.card≤2*L+3 := Finset.card_image_le.trans (by simp)
  have blockCap : blocked.card≤N+(2*L+3) :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add (card_pins_le N) entryCap)
  have pay (i : Fin f) :
      (∑ t : Bool, if i∈bank t then rank t+1 else 0)+(Fintype.card (Fin f)-1)+blocked.card <
        box.card := by
    have mix : (∑ t : Bool, if i∈bank t then rank t+1 else 0)≤n := by
      rw [Fintype.sum_bool]
      by_cases hb : i∈base
      · have hd : i∉deep := apart i hb
        simp [bank,rank,hb,hd]
        omega
      · simp [bank,rank,hb]
        split <;> omega
    simp only [Fintype.card_fin]
    have linsq := Nat.mul_le_mul_right L big
    by_cases warm : n<fixedDepthFirstLoan L
    · have noncopy : f≤n+3 := Nat.sub_le _ _
      unfold fixedDepthFirstLoan fixedDepthIndex at warm
      omega
    · have noncopy : f=2*L+7 := by
        rw [show f=fixedDepthNoncopySlots L n from rfl,noncopy_steady big (Nat.le_of_not_gt warm)]
        unfold fixedDepthSampleMarks
        omega
      omega
  obtain ⟨clock,avoid,gates,inj⟩ :=
    exists_paid_birth_clocks_on_boxes bank rank paidBanks paid (fun _ => blocked) (fun _ => box) pay
  refine ⟨⟨clock,fun i => (avoid i).1,inj,?_,?_,?_⟩⟩
  · intro i j same
    exact (avoid i).2 (same.symm ▸ Finset.mem_union_left entry (reflected_mem_pins j))
  · intro i j same
    exact (avoid i).2 (same.symm ▸ Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))
  · exact ⟨base,deep,Finset.disjoint_left.mpr (fun i hb hd => apart i hb hd),
      ⟨countBase,gates false⟩,⟨countDeep,gates true⟩⟩


abbrev fixedDepthCopyTotal (L n : ℕ) : ℕ :=
  PlacedHistory.loanOffset (fixedDepthCopyMarks L) (fixedDepthIndex L) n

/-- At a warmup birth one may block all older copy labels. In steady
state one needs only those actually present in the loan suffix. -/
def fixedDepthEarlierCopyOrdinals (L n : ℕ) : Finset ℕ :=
  if n < fixedDepthFirstLoan L then Finset.range (fixedDepthCopyTotal L n)
  else fixedDepthLoanOrdinals L n

private theorem earlierCopy_lt {L n j : ℕ} (mem : j∈fixedDepthEarlierCopyOrdinals L n) :
    j<fixedDepthCopyTotal L n := by
  unfold fixedDepthEarlierCopyOrdinals at mem
  split at mem
  · exact Finset.mem_range.mp mem
  · exact (Finset.mem_Ico.mp mem).2

/-- An older copy label paired at a later visit was already in the
set of earlier copy labels to avoid at the younger label's birth. -/
theorem fixedDepthEarlierCopy_mem_of_later {L n m j : ℕ} (big : 10≤L) (time : n≤m)
    (born : j<fixedDepthCopyTotal L n) (visit : j∈fixedDepthLoanOrdinals L m) :
    j∈fixedDepthEarlierCopyOrdinals L n := by
  unfold fixedDepthEarlierCopyOrdinals
  split
  · exact Finset.mem_range.mpr born
  · rename_i steady
    exact fixedDepthLoan_before_of_later big (Nat.le_of_not_gt steady) time born visit

/-- Future noncopy labels appear only at possible steady visits.
Future warmup labels must not be charged against this clock. -/
def fixedDepthFutureVisits (L n N : ℕ) : Finset ℕ :=
  (Finset.Ico (n+1) (n+L)).filter (fun m => fixedDepthFirstLoan L≤m ∧ m≤N)

/-- Any actual borrowed birth label is from one of the future visits
charged to its owner (independent of the numerical clock value). -/
theorem fixedDepthFutureVisits_mem_of_owner {L n m N : ℕ}
    (owner : n∈Finset.Ico (fixedDepthLoanCut L m) m) (bound : m≤N) :
    m∈fixedDepthFutureVisits L n N := by
  have loc := Finset.mem_Ico.mp owner
  have steady : fixedDepthFirstLoan L≤m := by
    by_contra no
    have impossible : m≤n := by simpa [fixedDepthLoanCut,Nat.lt_of_not_ge no] using loc.1
    exact (Nat.not_lt.mpr impossible) loc.2
  have lower : m-(L-1)≤n := by
    simpa [fixedDepthLoanCut,Nat.not_lt.mpr steady] using loc.1
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩,steady,bound⟩

private theorem copyTotal_warm_cap {L n : ℕ} (warm : n<fixedDepthFirstLoan L) :
    fixedDepthCopyTotal L n≤n+(L-1)-1 := by
  have sumCap : fixedDepthCopyTotal L n ≤
      ∑ _m ∈ Finset.Ico (fixedDepthIndex L) n, fixedDepthCopyMarks L n := by
    unfold fixedDepthCopyTotal PlacedHistory.loanOffset
    exact Finset.sum_le_sum (fun m mem =>
      Nat.div_le_div_right (Nat.sub_le_sub_right
        (Nat.add_le_add_right (Finset.mem_Ico.mp mem).2.le _) _))
  rw [Finset.sum_const_nat (fun _ _ => rfl),Nat.card_Ico] at sumCap
  have span : n-fixedDepthIndex L≤L-1 := by unfold fixedDepthFirstLoan at warm; omega
  have ceil : (L-1)*fixedDepthCopyMarks L n≤n+(L-1)-1 := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  exact sumCap.trans ((Nat.mul_le_mul_right _ span).trans ceil)

private theorem earlierCopy_steady_cap {L n : ℕ} (steady : fixedDepthFirstLoan L≤n) :
    (fixedDepthEarlierCopyOrdinals L n).card≤fixedDepthCopyDemand L n := by
  rw [fixedDepthEarlierCopyOrdinals,ite_eq_right (Nat.not_lt.mpr steady),
    fixedDepthLoanOrdinals,Nat.card_Ico,fixedDepthLoanLeft]
  omega

private theorem card_future_le (L n N : ℕ) :
    (fixedDepthFutureVisits L n N).card≤L-1 := by
  unfold fixedDepthFutureVisits
  apply (Finset.card_filter_le _ _).trans
  rw [Nat.card_Ico]
  omega

/-- Phase A can use any earlier copy assignment and any already
assigned noncopy clocks. In particular these clocks need not all
be distinct across births: only the displayed co-use sets are charged. -/
structure FixedDepthCopyClocks (L n N : ℕ) (box : Finset K)
    (old : Fin (fixedDepthCopyTotal L n) → K)
    (noncopy : ∀ m, Fin (fixedDepthNoncopySlots L m) → K) where
  clock : Fin (fixedDepthCopyMarks L n) → K
  mem : ∀ i, clock i∈box
  distinct : Function.Injective clock
  offPins : ∀ i (j : Fin N), clock i≠reflectedSite 1 j
  offEarlier : ∀ i (j : Fin (fixedDepthCopyTotal L n)),
    j.val∈fixedDepthEarlierCopyOrdinals L n → clock i≠old j
  offCurrent : ∀ i j, clock i≠noncopy n j
  offFuture : ∀ i (m : ℕ), m∈fixedDepthFutureVisits L n N → ∀ j, clock i≠noncopy m j

/-- The copy-only clock choice pays no mixed determinants, since the
noncopy pass has already paid them. The actual blockers are reflected
pins, enough earlier copy labels, and the noncopy labels of this birth
and of the possible future steady visits. No future warmup noncopy is charged. -/
theorem exists_fixedDepthCopyClocks_on_box {P L n N : ℕ} (big : 10≤L)
    (start : fixedDepthIndex L≤n) (bound : n≤N) (run : fixedDepthFirstLoan L≤N)
    (paid : (P.factorial : K)≠0) (box : Finset K) (wide : 2*N+1+5*(L*L)<box.card)
    (old : Fin (fixedDepthCopyTotal L n) → K)
    (noncopy : ∀ m, Fin (fixedDepthNoncopySlots L m) → K) :
    Nonempty (FixedDepthCopyClocks L n N box old noncopy) := by
  classical
  let earlier := (fixedDepthEarlierCopyOrdinals L n).attach.image
    (fun j => old ⟨j.val,earlierCopy_lt j.property⟩)
  let current := (Finset.univ : Finset (Fin (fixedDepthNoncopySlots L n))).image (noncopy n)
  let future := (fixedDepthFutureVisits L n N).biUnion
    (fun m => (Finset.univ : Finset (Fin (fixedDepthNoncopySlots L m))).image (noncopy m))
  let blocked := fixedDepthPins N ∪ (earlier ∪ (current ∪ future))
  have earlierCap : earlier.card≤(fixedDepthEarlierCopyOrdinals L n).card :=
    Finset.card_image_le.trans_eq Finset.card_attach
  have currentCap : current.card≤fixedDepthNoncopySlots L n := Finset.card_image_le.trans (by simp)
  have futureCap : future.card≤2*(L*L)+7*L := by
    calc
      _ ≤ ∑ m ∈ fixedDepthFutureVisits L n N, (fixedDepthSampleMarks L+3) := by
        apply Finset.card_biUnion_le.trans
        apply Finset.sum_le_sum
        intro m mem
        have steady := (Finset.mem_filter.mp mem).2.1
        exact Finset.card_image_le.trans (by rw [Finset.card_univ,Fintype.card_fin,noncopy_steady big steady])
      _ = (fixedDepthFutureVisits L n N).card*(fixedDepthSampleMarks L+3) :=
        Finset.sum_const_nat (fun _ _ => rfl)
      _ ≤ L*(fixedDepthSampleMarks L+3) :=
        Nat.mul_le_mul_right _ ((card_future_le L n N).trans (Nat.sub_le _ _))
      _ = _ := by unfold fixedDepthSampleMarks; ring
  have blockers : blocked.card≤N+(earlier.card+(current.card+future.card)) :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add (card_pins_le N)
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)))
  have chooseBudget : (Fintype.card (Fin (fixedDepthCopyMarks L n))-1)+blocked.card<box.card := by
    rw [Fintype.card_fin]
    have fresh := fixedDepthFresh_partition big start
    have linsq := Nat.mul_le_mul_right L big
    by_cases warm : n<fixedDepthFirstLoan L
    · have no : fixedDepthCopyDemand L n=0 := by simp [fixedDepthCopyDemand,warm]
      have eCap : earlier.card≤n+(L-1)-1 := by
        apply earlierCap.trans
        rw [fixedDepthEarlierCopyOrdinals,ite_eq_left warm,Finset.card_range]
        exact copyTotal_warm_cap warm
      unfold fixedDepthFirstLoan fixedDepthIndex at warm run
      omega
    · have eCap := earlierCap.trans (earlierCopy_steady_cap (Nat.le_of_not_gt warm))
      omega
  let bank : Empty → Finset (Fin (fixedDepthCopyMarks L n)) := Empty.elim
  let rank : Empty → ℕ := Empty.elim
  obtain ⟨clock,avoid,_,inj⟩ := exists_paid_birth_clocks_on_boxes bank rank (fun t => t.elim) paid
    (fun _ => blocked) (fun _ => box) (fun _ => by simpa using chooseBudget)
  refine ⟨⟨clock,fun i => (avoid i).1,inj,?_,?_,?_,?_⟩⟩
  · intro i j eq
    exact (avoid i).2 (eq.symm ▸ Finset.mem_union_left _ (reflected_mem_pins j))
  · intro i j mem eq
    have prev : old j∈earlier := Finset.mem_image.mpr ⟨⟨j.val,mem⟩,Finset.mem_attach _ _,rfl⟩
    exact (avoid i).2 (eq.symm ▸ Finset.mem_union_right _ (Finset.mem_union_left _ prev))
  · intro i j eq
    have now : noncopy n j∈current := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    exact (avoid i).2 (eq.symm ▸ Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_union_left _ now)))
  · intro i m mem j eq
    have next : noncopy m j∈future := Finset.mem_biUnion.mpr
      ⟨m,mem,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩
    exact (avoid i).2 (eq.symm ▸ Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_union_right _ next)))

end RKResearch.Certified.SDIRKReusableCohorts
