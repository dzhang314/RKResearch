module
public import RKCert.ReviewedNative.PolynomialTrackingTerminalRealNodes
@[expose] public section
namespace RKResearch.Certified.PolynomialTracking
open Polynomial
open RKCert.ReviewedNative.FiniteGaussianNodalLift
open scoped BigOperators
noncomputable section

/-- Extend a rule by zero-weight donor sites, preserving its moments.
Enumerate the active sites first, with the distinguished origin first. -/
theorem exists_extended_grid (S : Finset ℝ) (h0 : 0∈S) (n m : ℕ)
    (hs : S.card=n+1) (hn : n≤m)
    (b : ℝ→ℝ) :
    ∃ c : Fin (m+1)→ℝ, ∃ w : Fin (m+1)→ℝ,
      Function.Injective c ∧ c 0=0 ∧
      (∀ i : Fin (m+1), n < i.val → w i=0) ∧
      ∀ d : ℕ, ∑ i,w i*c i^d = ∑ x∈S,b x*x^d := by
  classical
  obtain ⟨T,hST,hT⟩ := Infinite.exists_superset_card_eq S (m+1) (by omega)
  let U := T\S
  have hU : U.card=m-n := by
    rw [Finset.card_sdiff_of_subset hST,hT,hs]
    omega
  let E := (Finset.equivFinOfCardEq hs).symm
  let z : S := ⟨0,h0⟩
  let e : Fin (n+1) ≃ S := (Equiv.swap 0 (E.symm z)).trans E
  have he : (e 0).val=0 := by simp [e,z]
  let f := (Finset.equivFinOfCardEq hU).symm
  let g : Fin (n+1) ⊕ Fin (m-n) → ℝ := Sum.elim (fun i=>(e i).val) (fun i=>(f i).val)
  have hg : Function.Injective g := by
    intro a b h
    cases a with
    | inl i =>
      cases b with
      | inl j => exact congrArg Sum.inl (e.injective (Subtype.ext h))
      | inr j =>
        have hj := (Finset.mem_sdiff.mp (f j).property).2
        change (e i).val=(f j).val at h
        exact False.elim (hj (h ▸ (e i).property))
    | inr i =>
      cases b with
      | inl j =>
        have hi := (Finset.mem_sdiff.mp (f i).property).2
        change (f i).val=(e j).val at h
        exact False.elim (hi (h.symm ▸ (e j).property))
      | inr j => exact congrArg Sum.inr (f.injective (Subtype.ext h))
  let k : Fin (m+1) ≃ Fin (n+1) ⊕ Fin (m-n) :=
    (finCongr (show m+1=(n+1)+(m-n) by omega)).trans finSumFinEquiv.symm
  let c := g∘k
  let w : Fin (m+1)→ℝ := fun i=>Sum.elim (fun j=>b (e j).val) (fun _=>0) (k i)
  refine ⟨c,w,hg.comp k.injective,?_,?_,?_⟩
  · have hk : k 0=Sum.inl 0 := by
      apply k.symm.injective
      rw [Equiv.symm_apply_apply]
      apply Fin.ext
      rfl
    simp [c,hk,g,he]
  · intro i hi
    cases h : k i with
    | inl j =>
      have hh := congrArg (fun a : Fin (m+1)=>a.val) (congrArg k.symm h)
      rw [Equiv.symm_apply_apply] at hh
      change i.val=j.val at hh
      have hj := j.isLt
      exfalso
      omega
    | inr j => simp [w,h]
  · intro d
    change (∑ i, (fun a : Fin (n+1) ⊕ Fin (m-n) =>
      Sum.elim (fun j=>b (e j).val) (fun _=>0) a*g a^d) (k i)) = _
    rw [Equiv.sum_comp k (fun a : Fin (n+1) ⊕ Fin (m-n) =>
      Sum.elim (fun j=>b (e j).val) (fun _=>0) a*g a^d), Fintype.sum_sum_type]
    simp only [g,Sum.elim_inl,Sum.elim_inr,zero_mul,Finset.sum_const_zero,add_zero]
    rw [Equiv.sum_comp e (fun x : S=>b x.val*x.val^d)]
    exact (Finset.sum_subtype S (fun x=>Iff.rfl) (fun x=>b x*x^d)).symm
/-- Real terminal rule on a full donor grid, with a prescribed
zero-weight tail of floor(p/2) slots. -/
theorem exists_terminal_grid (p M : ℕ) (hp : 3≤p) (hM : p≤M) :
    ∃ c : Fin (M+1)→ℝ, ∃ b : Fin (M+1)→ℝ,
      Function.Injective c ∧ c 0=0 ∧
      (∀ i : Fin (M+1), M-p/2 < i.val → b i=0) ∧
      ∀ d≤M, ∑ i,b i*c i^d = truncMoment (K:=ℝ) p d := by
  let e := M-2*(p/2)
  have hD : e+2*(p/2)=M := by dsimp [e]; omega
  obtain ⟨S,h0,hs,hQ⟩ := exists_terminal_quadrature p e hp
  have hs' : S.card=(M-p/2)+1 := by rw [hs]; omega
  obtain ⟨c,b,hc,hc0,hz,hmom⟩ := exists_extended_grid S h0 (M-p/2) M hs' (by omega)
    (cardinalMass (truncMass p) S id)
  refine ⟨c,b,hc,hc0,hz,?_⟩
  intro d hd
  rw [hmom d]
  have h := hQ (X^d) (by rw [hD]; exact le_trans (natDegree_X_pow_le _) hd)
  simpa [eval_pow,truncMass_X_pow] using h.symm
end
end RKResearch.Certified.PolynomialTracking
