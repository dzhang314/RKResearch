module

public import RKCert.ReviewedNative.PaidHullMoments
public import RKCert.ReviewedNative.PinnedClockQuadrature
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Pinned scalar quadrature over a paid unordered field -/

namespace RKResearch.Certified.PaidPinnedClockQuadrature

open Polynomial RKResearch.Certified.ParametricNodalMoments
  RKResearch.Certified.PinnedClockQuadrature RKResearch.Certified.SampleClockGates
open scoped Polynomial

variable {κ σ K : Type*} [Fintype κ] [Fintype σ] [DecidableEq κ] [DecidableEq σ]
    [Field K]

/-- The actual unordered-field scalar gate inventory. No positivity
or order context enters either the erased hull or the full hull. -/
noncomputable def paidPinnedGate (u : κ → K) :
    Option (κ ⊕ σ) → MvPolynomial σ K
  | none => hullMoment inverseIndexMass (Lagrange.nodal Finset.univ u) Finset.univ
  | some (Sum.inl i) =>
    hullMoment inverseIndexMass (Lagrange.nodal (Finset.univ.erase i) u) Finset.univ
  | some (Sum.inr i) =>
    hullMoment inverseIndexMass (Lagrange.nodal Finset.univ u) (Finset.univ.erase i)

theorem paidPinnedGate_live (u : κ → K) (size : Fintype.card κ < Fintype.card σ)
    (paid : ((Fintype.card (κ ⊕ σ)).factorial : K) ≠ 0) (j : Option (κ ⊕ σ)) :
    paidPinnedGate u j ≠ 0 := by
  cases j with
  | none =>
    apply paid_nodal_gate_live _ _ _ _ _ paid
    · simp only [Finset.card_univ]; exact size.le
    · simp only [Fintype.card_sum,Finset.card_univ]; omega
  | some j =>
    cases j with
    | inl i =>
      apply paid_nodal_gate_live _ _ _ _ _ paid
      · rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Finset.card_univ]
        omega
      · rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_sum]
        omega
    | inr i =>
      apply paid_nodal_gate_live _ _ _ _ _ paid
      · rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Finset.card_univ]
        omega
      · simp only [Fintype.card_sum,Finset.card_univ]; omega

private theorem paidPinnedGate_degree (u : κ → K) (j : Option (κ ⊕ σ)) (i : σ) :
    (paidPinnedGate u j).degreeOf i ≤ 1 := by
  cases j with
  | none => exact hullMoment_degree_le_one _ _ _ _
  | some j => cases j <;> exact hullMoment_degree_le_one _ _ _ _

omit [Fintype κ] [Fintype σ] [DecidableEq κ] [DecidableEq σ] in
private theorem split_nodal (u : κ → K) (x : σ → K)
    (s : Finset κ) (t : Finset σ) :
    Lagrange.nodal (s.disjSum t) (Sum.elim u x) =
      Lagrange.nodal s u * Lagrange.nodal t x := by
  simp only [Lagrange.nodal_eq, Finset.prod_disjSum, Sum.elim_inl, Sum.elim_inr]

private theorem erase_pin (i : κ) :
    (Finset.univ : Finset (κ ⊕ σ)).erase (Sum.inl i) =
      (Finset.univ.erase i).disjSum Finset.univ := by
  ext j
  cases j <;> simp

private theorem erase_free (i : σ) :
    (Finset.univ : Finset (κ ⊕ σ)).erase (Sum.inr i) =
      Finset.univ.disjSum (Finset.univ.erase i) := by
  ext j
  cases j <;> simp

/-- Choose the actual free clocks, unit cardinal weights, all
paid quadrature moments, and the fresh monomial nonmatch over
an arbitrary field. The size applies to the given box; the
caller may take the whole finite field or a finite subset of
an infinite field. The last inequality uses the formal
inverse-index moment and yields the next bush only when that
denominator is paid. -/
theorem exists_paid_pinned_quadrature_with_gates_tight_on_box {τ : Type*} [Fintype τ]
    (u : κ → K) (distinct : Function.Injective u)
    (size : Fintype.card κ < Fintype.card σ)
    (paid : ((Fintype.card (κ ⊕ σ)).factorial : K) ≠ 0)
    (extra : τ → MvPolynomial σ K) (extraLive : ∀ i, extra i ≠ 0)
    (budget : ℕ) (charge : ∀ i, (∑ j : τ, (extra j).degreeOf i) ≤ budget)
    (box : Finset K) (wide : 3*Fintype.card (κ ⊕ σ)+budget < box.card) :
    ∃ (x : σ → K) (w : κ ⊕ σ → K), (∀ i, x i ∈ box) ∧
      (∀ j, MvPolynomial.eval x (extra j) ≠ 0) ∧
      Function.Injective (Sum.elim u x) ∧ (∀ i, w i ≠ 0) ∧
      (∀ j < Fintype.card (κ ⊕ σ),
        (∑ i : κ ⊕ σ, w i * (Sum.elim u x i)^j) = 1 / ((j+1 : ℕ) : K)) ∧
      (∑ i : κ ⊕ σ, w i * (Sum.elim u x i)^(Fintype.card (κ ⊕ σ))) ≠
        1 / (((Fintype.card (κ ⊕ σ))+1 : ℕ) : K) := by
  classical
  let pins : Finset K := Finset.univ.image u
  let pairs : Finset (σ × σ) := Finset.univ.filter fun p => p.1 ≠ p.2
  let forbidden : Finset (σ × K) := Finset.univ.product pins
  let Q : Option (κ ⊕ σ) → MvPolynomial σ K := paidPinnedGate u
  let G : Option (κ ⊕ σ) ⊕ τ → MvPolynomial σ K := Sum.elim Q extra
  have pBound (i : σ) :
      (pairs.filter fun p => i=p.1 ∨ i=p.2).card ≤ 2*(Fintype.card σ-1) := by
    let L := ({i} : Finset σ).product (Finset.univ.erase i)
    let R := (Finset.univ.erase i).product ({i} : Finset σ)
    have part : pairs.filter (fun p => i=p.1 ∨ i=p.2) ⊆ L ∪ R := by
      intro p hp
      have ne : p.1≠p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      rcases (Finset.mem_filter.mp hp).2 with e | e
      · exact Finset.mem_union_left _ (Finset.mem_product.mpr
          ⟨Finset.mem_singleton.mpr e.symm,Finset.mem_erase.mpr ⟨ne.symm.trans_eq e.symm,Finset.mem_univ _⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_product.mpr
          ⟨Finset.mem_erase.mpr ⟨ne.trans_eq e.symm,Finset.mem_univ _⟩,Finset.mem_singleton.mpr e.symm⟩)
    calc
      _ ≤ (L ∪ R).card := Finset.card_le_card part
      _ ≤ L.card + R.card := Finset.card_union_le _ _
      _ = _ := by simp [L,R,two_mul]
  have fBound (i : σ) : (forbidden.filter fun p => i=p.1).card ≤ Fintype.card κ := by
    have part : forbidden.filter (fun p => i=p.1) ⊆ ({i} : Finset σ).product pins := by
      intro p hp
      have seen := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
      exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr (Finset.mem_filter.mp hp).2.symm,seen⟩
    calc
      _ ≤ (({i} : Finset σ).product pins).card := Finset.card_le_card part
      _ = pins.card := by simp
      _ ≤ _ := by simpa only [pins,Finset.card_univ] using
        (Finset.card_image_le (s:=(Finset.univ : Finset κ)) (f:=u))
  have gBound (i : σ) : (∑ j : Option (κ ⊕ σ), (Q j).degreeOf i) ≤
      Fintype.card (κ ⊕ σ)+1 := by
    calc
      _ ≤ ∑ _j : Option (κ ⊕ σ), (1 : ℕ) := Finset.sum_le_sum (fun j _ => paidPinnedGate_degree u j i)
      _ = _ := by simp
  have payBox (i : σ) : clockLoad G pairs forbidden i < box.card := by
    have p := pBound i
    have f := fBound i
    have g := gBound i
    have ex := charge i
    rw [Fintype.card_sum] at wide g
    simp only [clockLoad,Fintype.sum_sum_type,G,Sum.elim_inl,Sum.elim_inr]
    omega
  have Gne (j : Option (κ ⊕ σ) ⊕ τ) : G j ≠ 0 := by
    cases j with
    | inl j => exact paidPinnedGate_live u size paid j
    | inr j => exact extraLive j
  obtain ⟨x,hx,live,diff,exclude⟩ := exists_clock_choices_on_box G
    Gne pairs (fun p hp => (Finset.mem_filter.mp hp).2)
    forbidden (fun _ => box) payBox
  let c : κ ⊕ σ → K := Sum.elim u x
  let s : Finset (κ ⊕ σ) := Finset.univ
  let I : K[X] →ₗ[K] K := inverseIndexMass
  let w : κ ⊕ σ → K := fun i => I (Lagrange.basis s c i)
  have sep (i : κ) (j : σ) : x j ≠ u i :=
    exclude (j,u i) (Finset.mem_product.mpr
      ⟨Finset.mem_univ _,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)
  have inj : Function.Injective c := by
    rintro (i|i) (j|j) eq
    · exact congrArg Sum.inl (distinct eq)
    · exact False.elim (sep i j eq.symm)
    · exact False.elim (sep j i eq)
    · by_contra ne
      have bad : i ≠ j := fun e => ne (congrArg Sum.inr e)
      exact diff (i,j) (by simp [pairs,bad]) eq
  have hull : I (Lagrange.nodal s c) ≠ 0 := by
    rw [show s = Finset.univ.disjSum Finset.univ from rfl, split_nodal]
    exact fun z => live (Sum.inl none) ((hullMoment_eval _ _ _ _).trans z)
  have deletion (i : κ ⊕ σ) : I (Lagrange.nodal (s.erase i) c) ≠ 0 := by
    cases i with
    | inl i =>
      rw [show s = Finset.univ from rfl, erase_pin, split_nodal]
      exact fun z => live (Sum.inl (some (Sum.inl i))) ((hullMoment_eval _ _ _ _).trans z)
    | inr i =>
      rw [show s = Finset.univ from rfl, erase_free, split_nodal]
      exact fun z => live (Sum.inl (some (Sum.inr i))) ((hullMoment_eval _ _ _ _).trans z)
  have quadRead (j : ℕ) :
      PaidNodalQuadrature.quadr s c I (Polynomial.X^j) = ∑ i : κ ⊕ σ, w i * c i ^ j := by
    rw [PaidNodalQuadrature.quadr_apply]
    simp only [eval_pow, eval_X]
    rfl
  have nonempty : s.Nonempty := by
    have h : 0 < s.card := by
      rw [show s=Finset.univ from rfl, Finset.card_univ, Fintype.card_sum]
      omega
    exact Finset.card_pos.mp h
  refine ⟨x,w,hx,fun j => live (Sum.inr j),inj,?_,?_,?_⟩
  · intro i
    exact cardinal_weight_ne_zero I s c inj.injOn (Finset.mem_univ i) (deletion i)
  · intro j hj
    change (∑ i : κ ⊕ σ, w i * c i^j) = _
    rw [← quadRead, PaidNodalQuadrature.exact_below s c I inj.injOn (Polynomial.X^j),
      show I (Polynomial.X^j) = _ from inverseIndexMass_X_pow j]
    simpa only [natDegree_X_pow, s, Finset.card_univ] using hj
  · change (∑ i : κ ⊕ σ, w i * c i^(Fintype.card (κ ⊕ σ))) ≠ _
    have defect := nodal_next_monomial_ne I s c nonempty inj.injOn hull
    simpa only [quadRead, I, inverseIndexMass_X_pow, s, Finset.card_univ] using defect

/-- The original scalar budget is a specialization of the exact
ordered-pair count (which excludes diagonal pairs). -/
theorem exists_paid_pinned_quadrature_with_gates_on_box {τ : Type*} [Fintype τ]
    (u : κ → K) (distinct : Function.Injective u)
    (size : Fintype.card κ < Fintype.card σ)
    (paid : ((Fintype.card (κ ⊕ σ)).factorial : K) ≠ 0)
    (extra : τ → MvPolynomial σ K) (extraLive : ∀ i, extra i ≠ 0)
    (budget : ℕ) (charge : ∀ i, (∑ j : τ, (extra j).degreeOf i) ≤ budget)
    (box : Finset K) (wide : 3*Fintype.card (κ ⊕ σ)+1+budget < box.card) :
    ∃ (x : σ → K) (w : κ ⊕ σ → K), (∀ i, x i ∈ box) ∧
      (∀ j, MvPolynomial.eval x (extra j) ≠ 0) ∧
      Function.Injective (Sum.elim u x) ∧ (∀ i, w i ≠ 0) ∧
      (∀ j < Fintype.card (κ ⊕ σ),
        (∑ i : κ ⊕ σ, w i * (Sum.elim u x i)^j) = 1 / ((j+1 : ℕ) : K)) ∧
      (∑ i : κ ⊕ σ, w i * (Sum.elim u x i)^(Fintype.card (κ ⊕ σ))) ≠
        1 / (((Fintype.card (κ ⊕ σ))+1 : ℕ) : K) :=
  exists_paid_pinned_quadrature_with_gates_tight_on_box u distinct size paid extra extraLive
    budget charge box (by omega)

/-- No extra gates are required for the standalone scalar rule. -/
theorem exists_paid_pinned_quadrature_tight_on_box (u : κ → K) (distinct : Function.Injective u)
    (size : Fintype.card κ < Fintype.card σ)
    (paid : ((Fintype.card (κ ⊕ σ)).factorial : K) ≠ 0)
    (box : Finset K) (wide : 3*Fintype.card (κ ⊕ σ) < box.card) :
    ∃ (x : σ → K) (w : κ ⊕ σ → K), (∀ i, x i ∈ box) ∧
      Function.Injective (Sum.elim u x) ∧ (∀ i, w i ≠ 0) ∧
      (∀ j < Fintype.card (κ ⊕ σ),
        (∑ i : κ ⊕ σ, w i * (Sum.elim u x i)^j) = 1 / ((j+1 : ℕ) : K)) ∧
      (∑ i : κ ⊕ σ, w i * (Sum.elim u x i)^(Fintype.card (κ ⊕ σ))) ≠
        1 / (((Fintype.card (κ ⊕ σ))+1 : ℕ) : K) := by
  obtain ⟨x,w,hx,_,inj,hw,quad,witness⟩ :=
    exists_paid_pinned_quadrature_with_gates_tight_on_box u distinct size paid
      (fun j : Empty => j.elim) (fun j => j.elim) 0 (fun _ => by simp)
      box (by simpa only [add_zero] using wide)
  exact ⟨x,w,hx,inj,hw,quad,witness⟩

/-- The original standalone scalar rule keeps its previous box guard. -/
theorem exists_paid_pinned_quadrature_on_box (u : κ → K) (distinct : Function.Injective u)
    (size : Fintype.card κ < Fintype.card σ)
    (paid : ((Fintype.card (κ ⊕ σ)).factorial : K) ≠ 0)
    (box : Finset K) (wide : 3*Fintype.card (κ ⊕ σ)+1 < box.card) :
    ∃ (x : σ → K) (w : κ ⊕ σ → K), (∀ i, x i ∈ box) ∧
      Function.Injective (Sum.elim u x) ∧ (∀ i, w i ≠ 0) ∧
      (∀ j < Fintype.card (κ ⊕ σ),
        (∑ i : κ ⊕ σ, w i * (Sum.elim u x i)^j) = 1 / ((j+1 : ℕ) : K)) ∧
      (∑ i : κ ⊕ σ, w i * (Sum.elim u x i)^(Fintype.card (κ ⊕ σ))) ≠
        1 / (((Fintype.card (κ ⊕ σ))+1 : ℕ) : K) :=
  exists_paid_pinned_quadrature_tight_on_box u distinct size paid box (by omega)

end RKResearch.Certified.PaidPinnedClockQuadrature
