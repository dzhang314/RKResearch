module

public import RKCert.ReviewedNative.ClockBirthStep
public import RKCert.ReviewedNative.SDIRKMarkedStartLift
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # The actual first marked cohort with its next bank paid at birth -/

namespace RKResearch.Certified.SDIRKReusableCohorts

open NewtonTail ParametricNodalMoments PaidClockWeightSchedule TwoOrderMomentTail
open scoped Matrix

/-- In a sufficiently large finite search box the first marked cohort can be
constructed, including its two actual donors for the following
depth increase. All its labels avoid the whole nested future pin
set from the moment they are born. -/
theorem exists_paidMarked199_on_box_three {K : Type*} [Field K]
    (P : ℕ) (scope : 199≤P) (box : Finset K) (wide : 3*P<box.card) (paid : (P.factorial : K) ≠ 0) :
    ∃ (A : Matrix (Fin 10001) (Fin 10001) K) (b : Fin 10001 → K)
      (y : Fin 99 → K) (C : StageCohort A y 101),
      A.IsLowerTriangular ∧ (∀ i, A i i=1) ∧ HasOrder 199 A b ∧
      Function.Injective y ∧
      (∀ (i : Fin 99) (j : Fin (P/2)), y i ≠ reflectedSite 1 j) ∧
      MvPolynomial.eval y (sampleGramGate ({0,1} : Finset (Fin 99)) 98) ≠ 0 ∧
      ∀ i, C.stage i = protectedChronologicalEquiv 9801 101 99 (Sum.inr (Sum.inl (i.natAdd 2))) := by
  classical
  let pin : Fin 99 → K := reflectedSite 1
  let forbidden := (Finset.univ : Finset (Fin (P/2))).image (reflectedSite (1 : K))
  have pinWidth : forbidden.card ≤ P/2 := by
    simpa only [forbidden,Finset.card_univ,Fintype.card_fin] using
      (Finset.card_image_le (s:=(Finset.univ : Finset (Fin (P/2)))) (f:=reflectedSite (1:K)))
  have payNat (k : ℕ) (pos : 0<k) (small : k≤P) : (k : K) ≠ 0 :=
    natCast_ne_zero_of_paid_factorial paid pos small
  have pinDistinct : Function.Injective pin :=
    reflectedSite_injective_of_paid_casts 1 one_ne_zero (by omega) payNat
  have included (i : Fin 99) : pin i∈forbidden := by
    exact Finset.mem_image.mpr ⟨i.castLE (by omega),Finset.mem_univ _,rfl⟩
  let prepLoc : Fin 2 ↪ Fin 101 :=
    ⟨fun i => i.castAdd 99, fun i j h => Fin.ext (congrArg (fun z : Fin 101 => z.val) h)⟩
  let highLoc : Fin 99 ↪ Fin 101 :=
    ⟨fun i => i.natAdd 2, fun i j h => Fin.ext (by
      have hh := congrArg Fin.val h
      simp only [Fin.val_natAdd] at hh
      omega)⟩
  let take : Finset (Fin 99) := {0,1}
  let pre : Finset (Fin 101) := Finset.univ.image prepLoc
  let next : Finset (Fin 101) := take.image highLoc
  have two₀ : pre.card=2 :=
    (Finset.card_image_of_injective _ prepLoc.injective).trans (by decide)
  have two₁ : next.card=2 :=
    (Finset.card_image_of_injective take highLoc.injective).trans (by decide)
  let bank : Bool → Finset (Fin 101) := fun t => if t then next else pre
  let rank : Bool → ℕ := fun t => if t then 98 else 97
  have banks (t : Bool) : (bank t).card+2*rank t+1≤P := by
    cases t <;> simp [bank,rank,two₀,two₁] <;> omega
  have clockPay (i : Fin 101) :
      (∑ t : Bool, if i∈bank t then rank t+1 else 0) +
        Fintype.card (Fin 101)+forbidden.card < box.card := by
    have mix : (∑ t : Bool, if i∈bank t then rank t+1 else 0) ≤ 200 := by
      calc
        _ ≤ ∑ _t : Bool, 100 := by
          apply Finset.sum_le_sum
          intro t _
          cases t <;> simp [rank] <;> split <;> decide
        _ = 200 := by simp
    simp only [Fintype.card_fin]
    omega
  have weightPay : 199+2 < box.card := by omega
  obtain ⟨x,hx,bankLive,sites,w,wLive,quad,_⟩ :=
    exists_paid_birth_coefficients_on_boxes (p:=199) bank rank banks paid pin pinDistinct
      forbidden included (by simp) (fun _ => box) box clockPay weightPay
  let e : ((Empty ⊕ Fin 101) ⊕ Fin 99) ≃ Fin 99 ⊕ Fin 101 :=
    (Equiv.sumCongr (Equiv.emptySum Empty (Fin 101)) (Equiv.refl (Fin 99))).trans
      (Equiv.sumComm (Fin 101) (Fin 99))
  let c := Sum.elim pin x ∘ e
  let w' := w ∘ e
  let y : Fin 99 → K := x ∘ highLoc
  have clock (j : ℕ) (hj : j<199) :
      TwoOrderMomentTail.read w' c j 1 = 1/((j+1 : ℕ) : K) := by
    have sum := Fintype.sum_equiv e
      (fun i => w' i*c i^j) (fun i => w i*(Sum.elim pin x i)^j) (fun _ => rfl)
    exact (by simpa [TwoOrderMomentTail.read,TwoOrderMomentTail.row,dotProduct] using
      sum.trans (quad j hj))
  have xin : Function.Injective x := fun i j h => Sum.inr.inj
    (sites (show Sum.elim pin x (Sum.inr i) = Sum.elim pin x (Sum.inr j) from h))
  have prepDistinct : Function.Injective (fun i : Fin 2 => c (Sum.inl (Sum.inr (i.castAdd 99)))) :=
    xin.comp prepLoc.injective
  have prepGate : MvPolynomial.eval (fun i : Fin 2 => c (Sum.inl (Sum.inr (i.castAdd 99))))
      (sampleGramGate Finset.univ 97) ≠ 0 := by
    change MvPolynomial.eval (x ∘ prepLoc) (sampleGramGate Finset.univ 97) ≠ 0
    rw [← eval_sampleGramGate_image prepLoc Finset.univ]
    exact bankLive false
  have nextGate : MvPolynomial.eval y (sampleGramGate take 98) ≠ 0 := by
    change MvPolynomial.eval (x ∘ highLoc) (sampleGramGate take 98) ≠ 0
    rw [← eval_sampleGramGate_image highLoc take]
    exact bankLive true
  have payment (k : ℕ) (h : k≤P) : (k.factorial : K) ≠ 0 := by
    obtain ⟨j,hj⟩ := Nat.factorial_dvd_factorial h
    intro dead
    apply paid
    rw [hj,Nat.cast_mul,dead,zero_mul]
  obtain ⟨A₀,b₀,L,D,H,_⟩ := exists_paidDiagonalOneOddBootstrap_on_box 98
    box (by omega) (payment 197 (by omega))
  obtain ⟨A,b,C,l,d,h,_,_,loc⟩ :=
    exists_paidFirstMarkedHeadLift (n:=99) (high:=99) (by decide) H (payment 199 scope)
      1 one_ne_zero L D w' c rfl (fun i => wLive (Sum.inl i)) clock prepDistinct prepGate
  refine ⟨A,b,y,C,l,d,h,xin.comp highLoc.injective,?_,nextGate,loc⟩
  intro i j eq
  exact (hx (highLoc i)).2 (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,eq.symm⟩)

/-- The previous box interface keeps its original size guard. -/
theorem exists_paidMarked199_on_box {K : Type*} [Field K]
    (P : ℕ) (scope : 199≤P) (box : Finset K) (wide : 5*P<box.card) (paid : (P.factorial : K) ≠ 0) :
    ∃ (A : Matrix (Fin 10001) (Fin 10001) K) (b : Fin 10001 → K)
      (y : Fin 99 → K) (C : StageCohort A y 101),
      A.IsLowerTriangular ∧ (∀ i, A i i=1) ∧ HasOrder 199 A b ∧
      Function.Injective y ∧
      (∀ (i : Fin 99) (j : Fin (P/2)), y i ≠ reflectedSite 1 j) ∧
      MvPolynomial.eval y (sampleGramGate ({0,1} : Finset (Fin 99)) 98) ≠ 0 ∧
      ∀ i, C.stage i = protectedChronologicalEquiv 9801 101 99 (Sum.inr (Sum.inl (i.natAdd 2))) :=
  exists_paidMarked199_on_box_three P scope box (by omega) paid

/-- The original finite-field first birth is the full-field-box specialization. -/
theorem exists_paidMarked199_on_field {K : Type*} [Field K] [Fintype K]
    (P : ℕ) (scope : 199≤P) (wide : 5*P<Fintype.card K) (paid : (P.factorial : K) ≠ 0) :
    ∃ (A : Matrix (Fin 10001) (Fin 10001) K) (b : Fin 10001 → K)
      (y : Fin 99 → K) (C : StageCohort A y 101),
      A.IsLowerTriangular ∧ (∀ i, A i i=1) ∧ HasOrder 199 A b ∧
      Function.Injective y ∧
      (∀ (i : Fin 99) (j : Fin (P/2)), y i ≠ reflectedSite 1 j) ∧
      MvPolynomial.eval y (sampleGramGate ({0,1} : Finset (Fin 99)) 98) ≠ 0 ∧
      ∀ i, C.stage i = protectedChronologicalEquiv 9801 101 99 (Sum.inr (Sum.inl (i.natAdd 2))) :=
  exists_paidMarked199_on_box P scope Finset.univ (by simpa only [Finset.card_univ] using wide) paid

end RKResearch.Certified.SDIRKReusableCohorts
