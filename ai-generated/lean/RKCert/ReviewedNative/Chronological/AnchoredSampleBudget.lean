module

public import RKCert.ReviewedNative.Chronological.AnchoredChainSamples
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega

public section

/-! # All genuine finite starts charged to one terminal minor

The casts of the consecutive starts are distinct under the same units
as the divided-power bank. These are genuine kernel vectors, not a
sampled guess about a rational kernel. We keep the two endpoint
nullities explicit for a separate pencil calculation. -/

namespace RKResearch.Certified.Graded.Chronological

open Module Polynomial

variable {K : Type*} [Field K] {d g : ℕ} {κ η ν : Type*}
  [Fintype κ] [Fintype η] [Fintype ν] [DecidableEq κ] [DecidableEq η] [DecidableEq ν]

private theorem distinct_band_samples [DecidableEq K] (t : ℕ) (two : 2≤t)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K) ≠ 0) :
    let S := (Finset.Icc 1 (d-t)).image (fun j : ℕ => ((j+1 : ℕ):K))
    0 ∉ S ∧ S.card=d-t := by
  classical
  intro S
  have bounds (j) (hj : j ∈ Finset.Icc 1 (d-t)) : 1≤j ∧ j+1≤d := by
    have h := Finset.mem_Icc.mp hj
    omega
  have inject : Set.InjOn (fun j : ℕ => ((j+1 : ℕ):K)) (Finset.Icc 1 (d-t)) := by
    intro i hi j hj eq
    have bi := bounds i hi
    have bj := bounds j hj
    have t' : (i:K)=(j:K) := add_right_cancel (by
      simpa only [Nat.cast_add,Nat.cast_one] using eq :
      (i:K)+1=(j:K)+1)
    have bad (a b : ℕ) (h : a<b) (hb : b+1≤d) (eq : (a:K)=(b:K)) : False := by
      have nz := units (b-a) (by omega) (by omega)
      apply nz
      rw [Nat.cast_sub h.le,eq,sub_self]
    exact le_antisymm (le_of_not_gt fun h => bad j i h bi.2 t'.symm)
      (le_of_not_gt fun h => bad i j h bj.2 t')
  refine ⟨?_,?_⟩
  · intro z
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp z
    exact units _ (by omega) (bounds j hj).2 eq
  · change (Finset.image _ _).card=_
    rw [Finset.card_image_of_injOn inject,Nat.card_Icc,Nat.add_sub_cancel]

/-- Every nonzero full-column minor at the first-deficient exit pays
for the d−t genuine samples and for its two separate endpoint kernels.
The conclusion is a degree budget, not a generic-rank assertion. -/
theorem ResidualBand.first_deficient_full_minor_budget (P : ResidualBand K d g)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K) ≠ 0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 2≤g) (near : 2*g*g+5*g≤d+1)
    (G : (PhysicalPrefix (d+1) (g*g+5*g) → K) →ₗ[K] (η → K))
    (L : ((PhysicalPrefix (d+1) (g*g+5*g) → K) ⧸ prefixErrors P.W (g*g+5*g)) →ₗ[K] (κ → K))
    {t : ℕ} (two : 2≤t)
    (rows : ν → ChainPencilRow t κ η)
    (cols : ν ≃ Fin (t+1) × PhysicalPrefix (d+1) (g*g+5*g)) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (Reverse.annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T₀ (C₀ ⊓ Reverse.annih P.W)
    let c := g*g+5*g
    let I := PhysicalPrefix (d+1) c
    let W := prefixErrors P.W c
    let B := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    let H : Submodule K (I → K) := B.ker ⊓ T.ker
    rowIngress T₀ 0 (e (g-1)+1) (e g) < g →
    G.ker ⊔ H = ⊤ →
    let A := shiftedChainPencil (t := t) (L.comp W.mkQ) (L.comp T) (L.comp B) G
    let R := shiftedChainVariableRows (t := t) (κ := κ) (η := η)
    (A.submatrix rows cols).det ≠ 0 →
    (d-t) + finrank K (A.map (evalRingHom (0:K))).mulVecLin.ker +
      finrank K (affineLeading A R).mulVecLin.ker ≤ (Finset.univ.filter (fun i => rows i ∈ R)).card := by
  classical
  intro T₀ C₀ e c I W B T H short cover A R nonzero
  let S := (Finset.Icc 1 (d-t)).image (fun j : ℕ => ((j+1 : ℕ):K))
  obtain ⟨not_zero,card⟩ := distinct_band_samples t two units
  change 0∉S at not_zero
  change S.card=d-t at card
  have lower : (d-t) ≤ ∑ a ∈ S, finrank K (A.map (evalRingHom a)).mulVecLin.ker := by
    have le : (∑ _ ∈ S, 1) ≤ ∑ a ∈ S, finrank K (A.map (evalRingHom a)).mulVecLin.ker := by
      apply Finset.sum_le_sum
      intro a ha
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
      have h := Finset.mem_Icc.mp hj
      exact P.first_deficient_sample_nullity anchor origin units top tri large near G L
        (by omega : 0<j) two (by omega : j+t≤d) short cover
    have sc : (∑ _ ∈ S, (1:ℕ))=S.card := by simp
    rwa [sc,card] at le
  have budget := shiftedChainPencil_minor_budget (L.comp W.mkQ) (L.comp T) (L.comp B) G
    (insert 0 S) rows cols.toEmbedding nonzero
  change ((∑ a ∈ insert 0 S, (finrank K (A.map (evalRingHom a)).mulVecLin.ker -
      (Fintype.card (Fin (t+1) × I)-Fintype.card ν))) +
    (finrank K (affineLeading A R).mulVecLin.ker-(Fintype.card (Fin (t+1) × I)-Fintype.card ν))) ≤ _ at budget
  rw [← Fintype.card_congr cols, Nat.sub_self] at budget
  simp only [Nat.sub_zero,Finset.sum_insert not_zero] at budget
  have low := Nat.add_le_add_right
    (Nat.add_le_add_right lower (finrank K (A.map (evalRingHom (0:K))).mulVecLin.ker))
    (finrank K (affineLeading A R).mulVecLin.ker)
  rw [Nat.add_comm (finrank K (A.map (evalRingHom (0:K))).mulVecLin.ker)] at budget
  exact low.trans budget

end RKResearch.Certified.Graded.Chronological
