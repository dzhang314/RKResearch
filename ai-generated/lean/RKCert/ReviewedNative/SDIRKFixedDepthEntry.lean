module

public import RKCert.ReviewedNative.SDIRKMovingLoanLift
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Enter fixed depth through one actual paid moving jump -/

namespace RKResearch.Certified.SDIRKReusableCohorts

open NewtonTail ParametricNodalMoments PaidClockWeightSchedule
open scoped Matrix BigOperators

def fixedDepthIndex (L : ℕ) : ℕ := 2*(L*L)

def fixedDepthBeforeWidth (L : ℕ) : ℕ := movingWidth (fixedDepthIndex L-100)

/-- The copy-only block and the two disjoint sample-only banks
of the very first fixed-depth cohort. -/
abbrev FixedDepthEntryLabel (L : ℕ) := Fin (2*L+3) ⊕ (Fin 2 ⊕ Fin (2*(L+1)))

def fixedDepthEntryIndex (L : ℕ) :
    FixedDepthEntryLabel L ≃ Fin ((2*L+3)+(2+2*(L+1))) :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv

private noncomputable def entryGrid {K : Type*} [Field K] (p : ℕ) : Finset K := by
  classical
  exact Finset.univ.image (reflectedSite (a:=p+1) (1 : K))

private theorem entryGrid_card {K : Type*} [Field K] {p : ℕ} (two : 2≤p)
    (paid : (p.factorial : K) ≠ 0) : (entryGrid (K:=K) p).card=p+1 := by
  classical
  have distinct : Function.Injective (reflectedSite (a:=p+1) (1 : K)) :=
    reflectedSite_injective_of_paid_casts_up_to 1 one_ne_zero two le_rfl
      (fun _ pos small => natCast_ne_zero_of_paid_factorial paid pos small)
  simp [entryGrid,Finset.card_image_of_injective _ distinct]

theorem movingDepth_before_fixedDepth {L : ℕ} (big : 10≤L) :
    movingDepth (fixedDepthIndex L-1) = L-1 := by
  have square : 100≤L*L := Nat.mul_le_mul big big
  have nlarge : 106≤fixedDepthIndex L-1 := by dsimp [fixedDepthIndex]; omega
  rw [movingDepth_eq_sqrt nlarge]
  symm
  apply (Nat.eq_sqrt).mpr
  have strict : (L-1)*(L-1)<L*L := Nat.mul_self_lt_mul_self_iff.mpr (by omega)
  have root : L-1+1=L := by omega
  dsimp [fixedDepthIndex]
  rw [root]
  omega

/-- A paid table at the penultimate moving depth. The available
p+1-element grid itself is a large enough box, with no cardinality
assumption on the ambient paid field. -/
theorem exists_paidFixedDepthPrecursor {K : Type*} [Field K] (p L : ℕ)
    (big : 10≤L) (room : 12*(L*L)≤p) (paid : (p.factorial : K) ≠ 0) :
    Nonempty (MovingState K (2*fixedDepthIndex L-1) (fixedDepthIndex L-1)
      (fixedDepthBeforeWidth L)) := by
  let n := fixedDepthIndex L
  have square : 100≤L*L := Nat.mul_le_mul big big
  have start : 100≤n := by dsimp [n,fixedDepthIndex]; omega
  have budget : 6*n≤p := by dsimp [n,fixedDepthIndex]; omega
  have paidOld : ((2*n-1).factorial : K) ≠ 0 := by
    obtain ⟨j,hj⟩ := Nat.factorial_dvd_factorial (show 2*n-1≤p by omega)
    intro bad
    exact paid (by rw [hj,Nat.cast_mul,bad,zero_mul])
  have wide : 3*(2*n-1)<(entryGrid (K:=K) p).card := by
    rw [entryGrid_card (by omega) paid]
    omega
  have exactIndex : 99+(n-100)=n-1 := by omega
  have result := exists_paidMovingState_on_box_three (K:=K) (2*n-1) (n-100)
    (by rw [exactIndex]; omega) (entryGrid p) wide paidOld
  rw [exactIndex] at result
  exact result

/-- An actual first fixed-depth entry, with literal marked rows in
the extra block and two paid, disjoint sample-only banks. No global
loan schedule is contained in this local state. -/
structure FixedDepthEntry (K : Type*) [Field K] (p L extra : ℕ) where
  before : MovingState K (2*fixedDepthIndex L-1) (fixedDepthIndex L-1) (fixedDepthBeforeWidth L)
  A : Matrix (Fin (fixedDepthBeforeWidth L+extra)) (Fin (fixedDepthBeforeWidth L+extra)) K
  b : Fin (fixedDepthBeforeWidth L+extra) → K
  closed : CohortClosedPrefix before.A A
  lower : A.IsLowerTriangular
  diagonal : ∀ i, A i i=1
  order : HasOrder (2*fixedDepthIndex L+1) A b
  cohort : PlacedCohort A (FixedDepthEntryLabel L) (fixedDepthIndex L+L+2)
  distinct : Function.Injective cohort.clock
  offPins : ∀ i (j : Fin (p/2)), cohort.clock i ≠ reflectedSite 1 j
  position : ∀ i, (cohort.rows.stage i).val =
    fixedDepthBeforeWidth L+2*(L+1)+(fixedDepthEntryIndex L i).val
  base : MvPolynomial.eval (fun i : Fin 2 => cohort.clock (Sum.inr (Sum.inl i)))
    (sampleGramGate Finset.univ (fixedDepthIndex L-1)) ≠ 0
  deep : MvPolynomial.eval (fun i : Fin (2*(L+1)) => cohort.clock (Sum.inr (Sum.inr i)))
    (sampleGramGate Finset.univ (fixedDepthIndex L-L-1)) ≠ 0

set_option maxHeartbeats 1500000 in
/-- Construct the first fixed-depth copy-only and sample-only
marked coordinates by the same actual jump. This first birth uses
no loan. It pays its own preparatory sample and the two separately
placed banks for the next lift; future loans need separate choices. -/
theorem exists_paidFixedDepthEntry {K : Type*} [Field K] (p L : ℕ)
    (big : 10≤L) (room : 12*(L*L)≤p) (paid : (p.factorial : K) ≠ 0) :
    Nonempty (FixedDepthEntry K p L (2*fixedDepthIndex L+2)) := by
  classical
  let n := fixedDepthIndex L
  let old := fixedDepthBeforeWidth L
  let prep := 2*(L+1)
  let high := n+3-prep
  have square : 10*L≤L*L := Nat.mul_le_mul_right _ big
  have square₀ : 100≤L*L := Nat.mul_le_mul big big
  have budget : 6*n≤p := by dsimp [n,fixedDepthIndex]; omega
  have nlo : 200≤n := by dsimp [n,fixedDepthIndex]; omega
  have lin : 20*L≤n := by dsimp [n,fixedDepthIndex]; omega
  have shape : prep+high=n+3 := by dsimp [prep,high]; omega
  have enoughSlots : (2*L+3)+(2+2*(L+1))≤high := by dsimp [prep,high]; omega
  let take : FixedDepthEntryLabel L ↪ Fin high :=
    (fixedDepthEntryIndex L).toEmbedding.trans (Fin.castLEEmb enoughSlots)
  let prepPlace := Fin.castAddEmb (n:=prep) high
  let highPlace : Fin high ↪ Fin (prep+high) := Fin.natAddEmb prep
  let fullPlace := take.trans highPlace
  let baseLabel : Fin 2 ↪ FixedDepthEntryLabel L :=
    ⟨fun i => Sum.inr (Sum.inl i), fun _ _ eq => Sum.inl.inj (Sum.inr.inj eq)⟩
  let deepLabel : Fin (2*(L+1)) ↪ FixedDepthEntryLabel L :=
    ⟨fun i => Sum.inr (Sum.inr i), fun _ _ eq => Sum.inr.inj (Sum.inr.inj eq)⟩
  let basePlace := baseLabel.trans fullPlace
  let deepPlace := deepLabel.trans fullPlace
  let pre : Finset (Fin (prep+high)) := Finset.univ.image prepPlace
  let base : Finset (Fin (prep+high)) := Finset.univ.image basePlace
  let deep : Finset (Fin (prep+high)) := Finset.univ.image deepPlace
  let bank : Option Bool → Finset (Fin (prep+high)) :=
    fun t => match t with
    | none => pre
    | some false => base
    | some true => deep
  let rank : Option Bool → ℕ :=
    fun t => match t with
    | none => n-L-2
    | some false => n-1
    | some true => n-L-1
  have countPre : pre.card=prep := by simp [pre,Finset.card_image_of_injective _ prepPlace.injective]
  have countBase : base.card=2 := by simp [base,Finset.card_image_of_injective _ basePlace.injective]
  have countDeep : deep.card=2*(L+1) := by
    simp [deep,Finset.card_image_of_injective _ deepPlace.injective]
  have paidBanks (t : Option Bool) : (bank t).card+2*rank t+1≤p := by
    rcases t with _ | (_|_) <;> simp [bank,rank,countPre,countBase,countDeep,prep] <;> omega
  have preLt (i : Fin (prep+high)) (hi : i∈pre) : i.val<prep := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact j.isLt
  have highGe (i : Fin (prep+high)) (hi : i∈base ∨ i∈deep) : prep ≤ i.val := by
    rcases hi with hi|hi
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
      change prep≤prep+(take (baseLabel j)).val
      omega
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
      change prep≤prep+(take (deepLabel j)).val
      omega
  have noCommon (i : Fin (prep+high)) (hb : i∈base) (hd : i∈deep) : False := by
    obtain ⟨j,_,eqB⟩ := Finset.mem_image.mp hb
    obtain ⟨k,_,eqD⟩ := Finset.mem_image.mp hd
    have eq := fullPlace.injective (eqB.trans eqD.symm)
    exact Sum.inl_ne_inr (Sum.inr.inj eq)
  let pins := (Finset.univ : Finset (Fin (p/2))).image (reflectedSite (1 : K))
  let box := entryGrid (K:=K) p
  have cardBox : box.card=p+1 := entryGrid_card (by omega) paid
  have pinCap : pins.card≤p/2 := Finset.card_image_le.trans (by simp)
  have clockPay (i : Fin (prep+high)) :
      (∑ t : Option Bool, if i∈bank t then rank t+1 else 0) +
        (Fintype.card (Fin (prep+high))-1) + pins.card < box.card := by
    have mix : (∑ t : Option Bool, if i∈bank t then rank t+1 else 0)≤n := by
      rw [Fintype.sum_option,Fintype.sum_bool]
      by_cases a₀ : i∈pre
      · have h := preLt i a₀
        have nb : i∉base := fun b => by have := highGe i (Or.inl b); omega
        have nd : i∉deep := fun d => by have := highGe i (Or.inr d); omega
        simp [bank,rank,a₀,nb,nd]
        omega
      · by_cases b₀ : i∈base
        · have nd : i∉deep := noCommon i b₀
          simp [bank,rank,a₀,b₀,nd]
          omega
        · simp [bank,rank,a₀,b₀]
          split <;> omega
    rw [Fintype.card_fin,cardBox]
    omega
  obtain ⟨fresh,avoid,gates,freshDistinct⟩ :=
    exists_paid_birth_clocks_on_boxes bank rank paidBanks paid (fun _ => pins)
      (fun _ => box) clockPay
  let fixed : Fin (n-1) → K := reflectedSite 1
  have den (i : ℕ) (pos : 0 < i) (small : i≤p) : (i : K) ≠ 0 :=
    natCast_ne_zero_of_paid_factorial paid pos small
  have fixedDistinct : Function.Injective fixed :=
    reflectedSite_injective_of_paid_casts 1 one_ne_zero (by omega) den
  have fixedMem (i : Fin (n-1)) : fixed i∈pins := by
    exact Finset.mem_image.mpr ⟨i.castLE (by omega),Finset.mem_univ _,rfl⟩
  have count : Fintype.card (Fin (n-1) ⊕ Fin (prep+high))=(2*n+1)+1 := by
    simp [shape]
    omega
  have weightPay : (Finset.univ : Finset (Fin (n-1) ⊕ Fin (prep+high))).card+1<box.card := by
    rw [Finset.card_univ,count,cardBox]
    omega
  obtain ⟨_,w,live,quad,_⟩ := exists_paid_chosen_birth_weights_on_box fixed fresh fixedDistinct
    freshDistinct (fun i j same => (avoid j).2 (same.symm ▸ fixedMem i)) count Finset.univ box weightPay
  let e : ((Empty ⊕ Fin (prep+high)) ⊕ Fin (n-1)) ≃ Fin (n-1) ⊕ Fin (prep+high) :=
    (Equiv.sumCongr (Equiv.emptySum Empty (Fin (prep+high))) (Equiv.refl (Fin (n-1)))).trans
      (Equiv.sumComm (Fin (prep+high)) (Fin (n-1)))
  let c := Sum.elim fixed fresh ∘ e
  let w' := w ∘ e
  have quad' (j : ℕ) (hj : j<2*n+1) :
      TwoOrderMomentTail.read w' c j 1 = 1/((j+1 : ℕ) : K) := by
    have sum := Fintype.sum_equiv e
      (fun i => w' i*c i^j) (fun i => w i*(Sum.elim fixed fresh i)^j) (fun _ => rfl)
    exact (by simpa [TwoOrderMomentTail.read,TwoOrderMomentTail.row,dotProduct] using
      sum.trans (quad j hj))
  obtain ⟨S⟩ := exists_paidFixedDepthPrecursor (K:=K) p L big room paid
  let prev := S.placed.birth (n-1) S.first (Nat.lt_succ_self _)
  have actualDepth : movingDepth (n-1)=L-1 := movingDepth_before_fixedDepth big
  have gradePrev : movingGrade (n-1)=n+L := by
    unfold movingGrade
    rw [actualDepth]
    omega
  let borrowed : StageCohort S.A prev.clock (n+L) := gradePrev ▸ prev.rows
  let copy : StageCohort S.A (fun i : Empty => (i.elim : K)) (n+2) :=
    ⟨⟨Empty.elim,fun i => i.elim⟩,fun i => i.elim,fun i => i.elim⟩
  obtain ⟨B₀,baseSize,baseGate⟩ := S.nextBanks.base
  obtain ⟨B₁,deepSize,deepGate⟩ := S.nextBanks.deep
  have oldOrder : HasOrder (2*n-1) S.A S.b :=
    (congrArg (fun k => HasOrder k S.A S.b) (show 2*(n-1)+1=2*n-1 by omega)).mp S.order
  have paidOrder : ((2*n+1).factorial : K) ≠ 0 := by
    obtain ⟨k,hk⟩ := Nat.factorial_dvd_factorial (show 2*n+1≤p by omega)
    intro bad
    exact paid (by rw [hk,Nat.cast_mul,bad,zero_mul])
  have borrowedBase : MvPolynomial.eval prev.clock (sampleGramGate B₀ (n-1-1)) ≠ 0 := baseGate
  have borrowedCount : B₁.card=2*L := by
    change B₁.card=2*(movingDepth (n-1)+1) at deepSize
    rw [actualDepth] at deepSize
    simpa only [Nat.sub_add_cancel (show 1≤L by omega)] using deepSize
  have borrowedDeep : MvPolynomial.eval prev.clock (sampleGramGate B₁ (n-L-1)) ≠ 0 := by
    change MvPolynomial.eval prev.clock
      (sampleGramGate B₁ ((n-1)-movingDepth (n-1)-1)) ≠ 0 at deepGate
    rw [actualDepth] at deepGate
    have eq : (n-1)-(L-1)-1=n-L-1 := by omega
    rw [eq] at deepGate
    exact deepGate
  have priorDistinct : Function.Injective prev.clock := S.distinct _ _ _
  have prepGate : MvPolynomial.eval (fun i : Fin prep => c (Sum.inl (Sum.inr (i.castAdd high))))
      (sampleGramGate Finset.univ (n-(L+1)-1)) ≠ 0 := by
    change MvPolynomial.eval (fresh ∘ prepPlace) (sampleGramGate Finset.univ (n-(L+1)-1)) ≠ 0
    rw [← eval_sampleGramGate_image prepPlace Finset.univ,
      show n-(L+1)-1=rank none by dsimp [rank]; omega]
    exact gates none
  obtain ⟨A,b,C,lower,diag,order,oldSame,oldClosed,loc⟩ :=
    borrowed.exists_paidJumpCopyLift copy id (by omega) (by omega) oldOrder paidOrder B₀ B₁
      baseSize borrowedCount priorDistinct.injOn priorDistinct.injOn borrowedBase borrowedDeep
      1 one_ne_zero S.lower S.diagonal w' c rfl (fun i => live (Sum.inl i) (Finset.mem_univ _))
      quad' (fun i => i.elim) Finset.univ (by simp [prep])
      (freshDistinct.comp prepPlace.injective).injOn prepGate
  let born : PlacedCohort A (Fin high) (n+L+2) := ⟨fresh ∘ highPlace,C⟩
  let mark := born.restrict take
  have exactWidth : (prep+high)+(n-1)=2*n+2 := by omega
  change Nonempty (FixedDepthEntry K p L (2*n+2))
  rw [← exactWidth]
  refine ⟨⟨S,A,b,⟨oldSame,oldClosed⟩,lower,diag,order,mark,?_,?_,?_,?_,?_⟩⟩
  · exact freshDistinct.comp fullPlace.injective
  · intro i j coincides
    apply (avoid (fullPlace i)).2
    change fresh (fullPlace i) = reflectedSite 1 j at coincides
    rw [coincides]
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  · intro i
    change (C.stage (take i)).val = old+prep+(fixedDepthEntryIndex L i).val
    rw [loc]
    change old+(prep+(fixedDepthEntryIndex L i).val) = _
    omega
  · change MvPolynomial.eval (fresh ∘ basePlace) (sampleGramGate Finset.univ (n-1)) ≠ 0
    rw [← eval_sampleGramGate_image basePlace Finset.univ]
    exact gates (some false)
  · change MvPolynomial.eval (fresh ∘ deepPlace) (sampleGramGate Finset.univ (n-L-1)) ≠ 0
    rw [← eval_sampleGramGate_image deepPlace Finset.univ]
    exact gates (some true)

end RKResearch.Certified.SDIRKReusableCohorts
