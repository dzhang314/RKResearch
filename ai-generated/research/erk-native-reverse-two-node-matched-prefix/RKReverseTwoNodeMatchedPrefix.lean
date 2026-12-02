module

public import RKReverseTwoNodePrefix
public import RKReverseTwoNodePaidRatio
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Strict physical two-clock confinement with matched repeated reads -/
namespace RKResearch.Certified.Graded.Reverse.TwoNode

open RKResearch.Certified.Graded RKCert.ReverseTwoNode
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}

/-- Two-clock confinement on a strictly measured physical prefix
also holds when the only possible doubled repeats match the measured
head/companion ratio of the first opening at that clock, rather than
both being silent. The relation is tested on the original receiver;
no independent reversed order or shifted adjoint row is used. -/
theorem two_node_confinement_on_prefix_of_matched_repeats
    (ord : Fin s ≃ Fin s) (N : (Fin s → K) →ₗ[K] (Fin s → K)) (hN : Causal ord N)
    (y h g : Fin s → K) (r : FourLowRows N y h g) (cut : ℕ)
    (hz : ∀ i,y i=0 → h i=0)
    (guard : ∀ a b j : Fin s,ord a<ord b → ord b<ord j → (ord j).val<cut →
      h a≠0 → h b≠0 → y b=2*y a → y j=y b → g j*h b=g b*h j)
    (hmany : ∀ t u : K,∃ i,(ord i).val<cut ∧ h i≠0 ∧ y i≠t ∧ y i≠u) : False := by
  classical
  obtain ⟨b,e2⟩ := r.second
  obtain ⟨q,l,e3⟩ := r.third
  obtain ⟨k,e,e4⟩ := r.advance
  obtain ⟨i,h₀,pre₀⟩ := earliest ord (fun i => h i≠0) (by obtain ⟨i,_,hh,_,_⟩:=hmany 0 0; exact ⟨i,hh⟩)
  let t := y i
  have ht : t≠0 := fun a=>h₀ (hz i a)
  have p0 (w) (hw : ∀j, ord j<ord i → w j=0) : N w i=0 := hN i w hw
  have htail (j) (hj : ord j < ord i) : h j=0 := not_not.mp (pre₀ j hj)
  have gtail (j) (hj : ord j < ord i) : g j=0 := by
    have he := r.first j
    rw [hN j h (fun j' hj'=>htail j' (lt_trans hj' hj)),htail j hj,mul_zero,zero_div,zero_add] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (by norm_num)
  have p₁ := r.first i
  have p₂ := e2 i
  have p₃ := e3 i
  have p₄ := e4 i
  rw [p0 h htail] at p₁
  rw [p0 _ (by intro j hj; simp [powerWeight,htail j hj])] at p₂ p₃
  rw [p0 g gtail] at p₄
  obtain ⟨_,_,b',ql,ke⟩ := head_first ht h₀ p₁ p₂ p₃ p₄
  change b=4*t/3 at b'
  obtain ⟨v,hv,pre⟩ := earliest ord (fun j => h j≠0 ∧ y j≠t) (by
    obtain ⟨j,_,hj,ht',_⟩:=hmany t t; exact ⟨j,hj,ht'⟩)
  let u := y v
  have hu : u≠0 := fun a=>hv.1 (hz v a)
  have hut : u≠t := hv.2
  have only_t (j) (hj : ord j < ord v) : y j=t ∨ h j=0 := by
    by_cases h' : h j=0
    · exact Or.inr h'
    · exact Or.inl (by by_contra h''; exact pre j hj ⟨h',h''⟩)
  have powers (j) (hj : ord j ≤ ord v) (n : ℕ) : N (powerWeight y h n) j=t^n*N h j := by
    apply prefix_one hN
    intro j' hj'
    rcases only_t j' (lt_of_lt_of_le hj' hj) with yy|hh <;> simp [powerWeight, *]
  have early (j) (hj : ord j ≤ ord v) : g j=gain t (y j)*h j := by
    apply previous_gain ht
    have w := e2 j
    rw [powers j hj 1,pow_one,r.first,b'] at w
    exact w
  have atV : N g v=gain t t*N h v := by
    apply prefix_one hN; intro j hj
    rw [early j hj.le]
    rcases only_t j hj with yy|hh <;> simp [*]
  have init₃ := e3 v
  rw [powers v le_rfl 2,r.first] at init₃
  have init₄ := (atV.symm.trans (e4 v))
  rw [r.first] at init₄
  obtain ⟨den,gu,es,ls⟩ := head_second ht hu hut hv.1 (early v le_rfl) ql ke init₃ init₄
  have coeff (x : K) : q+l*x=t^2+slope t u*(u-t)*(x-t) := by
    rw [←ls]; linear_combination ql
  have grow (x : K) : k+e*x=slope t u*(x-t) := by
    rw [←es]; linear_combination ke
  have firstBeforeSecond : ord i<ord v := by
    refine lt_of_le_of_ne (le_of_not_gt (fun earlyV=>pre₀ v earlyV hv.1)) ?_
    intro same
    exact hut (congrArg y (ord.injective same).symm)
  let Invariant (j : Fin s) : Prop := (y j=t ∨ y j=u ∨ h j=0) ∧ g j=gain t (y j)*h j
  have main (x : Fin s) : (ord x).val<cut → Invariant x := by
    apply (measure (fun j => (ord j).val)).wf.induction x
    intro j ih inCut
    by_cases after : ord v<ord j
    swap
    · have through : ord j≤ord v := le_of_not_gt after
      refine ⟨?_,early j through⟩
      rcases lt_or_eq_of_le through with before|same
      · exact (only_t j before).elim Or.inl (fun zero=>Or.inr (Or.inr zero))
      · exact Or.inr (Or.inl (congrArg y (ord.injective same)))
    have prev (j' : Fin s) (hj : ord j'<ord j) : Invariant j' :=
      ih j' hj (Nat.lt_trans hj inCut)
    let htVec : (Fin s → K) := fun j' => if y j'=t then h j' else 0
    let huVec : (Fin s → K) := fun j' => if y j'=u then h j' else 0
    let T := N htVec j
    let S := N huVec j
    have extval (w : (Fin s → K)) (F : K→K) (hf : ∀j',ord j'<ord j→ w j'=F (y j')*h j') :
        N w j=F t*T+F u*S := by
      apply prefix_two hN j w htVec huVec (F t) (F u)
      intro j' hj; rw [hf j' hj]
      rcases (prev j' hj).1 with yt|yu|hh
      · simp [htVec,huVec,yt,hut.symm]
      · simp [htVec,huVec,yu,hut]
      · simp [htVec,huVec,hh]
    have o1 := (extval h (fun _=>1) (by simp)).symm.trans (r.first j)
    have o2 := (extval (powerWeight y h 1) id (by simp [powerWeight])).symm.trans (e2 j)
    have o3 := (extval (powerWeight y h 2) (fun x=>x^2) (by simp [powerWeight])).symm.trans (e3 j)
    have o4 := (extval g (gain t) (fun j' hj=>(prev j' hj).2)).symm.trans (e4 j)
    have safe : y j=u → u≠2*t ∨ g j=gain t (y j)*h j := by
      intro same
      by_cases doubled : u=2*t
      · right
        have cross := guard i v j firstBeforeSecond after inCut h₀ hv.1 doubled same
        have gv : g v=gain t (y j)*h v := by
          change y j=y v at same
          rw [same]
          exact early v le_rfl
        apply mul_right_cancel₀ hv.1
        rw [cross,gv]
        ring
      · exact Or.inl doubled
    rw [b'] at o2
    rw [coeff] at o3
    rw [grow] at o4
    obtain ⟨gj,jzero⟩ := two_node_step_of_paid_repeat_ratio ht hu hut den (by simpa only [one_mul] using o1) o2 o3 o4 safe
    refine ⟨?_,gj⟩
    rcases mul_eq_zero.mp jzero with hv|hv
    · rcases mul_eq_zero.mp hv with h0|h0
      · rcases mul_eq_zero.mp h0 with h0|h0
        · exact Or.inr (Or.inr (hz j h0))
        · exact Or.inl (sub_eq_zero.mp h0)
      · exact Or.inr (Or.inl (sub_eq_zero.mp h0))
    · exact Or.inr (Or.inr hv)
  obtain ⟨j,jCut,hh,ht',hu'⟩ := hmany t u
  exact ((main j jCut).1.elim ht' (fun e=>e.elim hu' hh))


#print axioms two_node_confinement_on_prefix_of_matched_repeats

end RKResearch.Certified.Graded.Reverse.TwoNode
end
