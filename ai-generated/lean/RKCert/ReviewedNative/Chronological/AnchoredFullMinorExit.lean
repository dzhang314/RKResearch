module

public import RKCert.ReviewedNative.Chronological.AnchoredChainEndpoints
import Mathlib.Data.Finset.Card
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

public section

/-! # A row-selected full minor cannot survive both endpoint losses -/

namespace RKResearch.Certified.Graded.Chronological

open Module Polynomial

private theorem chain_row_count {κ η ν : Type*} [Fintype κ] [Fintype η] [Fintype ν]
    [DecidableEq κ] [DecidableEq η] {t : ℕ} (rows : ν ↪ ChainPencilRow t κ η)
    (retain : ∀ j : (Fin t × κ) ⊕ η, ∃ i, rows i = Sum.inr j) :
    let R := shiftedChainVariableRows (t := t) (κ := κ) (η := η)
    (Finset.univ.filter (fun i => rows i ∈ R)).card +
      (t * Fintype.card κ + Fintype.card η) = Fintype.card ν := by
  classical
  intro R
  let C := {i : ν // rows i ∉ R}
  have out (j : (Fin t × κ) ⊕ η) : Sum.inr j ∉ R := by
    intro h
    obtain ⟨_,_,e⟩ := Finset.mem_map.mp h
    cases e
  choose f hf using retain
  let F : ((Fin t × κ) ⊕ η) → C := fun j => ⟨f j,by rw [hf]; exact out _⟩
  have inj : Function.Injective F := by
    intro i j e
    exact Sum.inr_injective ((hf i).symm.trans ((congrArg rows (congrArg Subtype.val e)).trans (hf j)))
  have onto : Function.Surjective F := by
    intro i
    cases h : rows i.val with
    | inl j =>
      have hit : Sum.inl j ∈ R := Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩
      exact (i.property (h ▸ hit)).elim
    | inr j =>
      exact ⟨j,Subtype.ext (rows.injective ((hf j).trans h.symm))⟩
  have size := Fintype.card_congr (Equiv.ofBijective F ⟨inj,onto⟩)
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at size
  rw [size,Fintype.card_subtype]
  exact (Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => rows i ∈ R)).trans
    Finset.card_univ

/-- At the first-deficient cut, for t=g−h, any full-column minor
retaining every shift and head row vanishes identically. This is a
statement about the literal polynomial matrix, not the subsequent
choice of a rational moving basis. -/
theorem ResidualBand.first_deficient_full_minor_zero
    {K κ η ν : Type*} [Field K] {d g : ℕ}
    [Fintype κ] [Fintype η] [Fintype ν] [DecidableEq κ] [DecidableEq η] [DecidableEq ν]
    (P : ResidualBand K d g) (anchor : P.x 0=0)
    (origin : ∀ w∈P.W, w 0=0) (units : ∀ k : ℕ, 0<k → k≤d → (k:K) ≠ 0)
    (top : P.TopPaid) (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (near : 2*g*g+5*g≤d+1)
    (G : (PhysicalPrefix (d+1) (g*g+5*g) → K) →ₗ[K] (η → K))
    (L : ((PhysicalPrefix (d+1) (g*g+5*g) → K) ⧸ prefixErrors P.W (g*g+5*g)) ≃ₗ[K] (κ → K)) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (Reverse.annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T₀ (C₀ ⊓ Reverse.annih P.W)
    let c := g*g+5*g
    let I := PhysicalPrefix (d+1) c
    let W := prefixErrors P.W c
    let B := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    let H : Submodule K (I → K) := B.ker ⊓ T.ker
    let h := finrank K H
    let t := g-h
    rowIngress T₀ 0 (e (g-1)+1) (e g) < g →
    IsCompl G.ker H →
    ∀ (rows : ν ↪ ChainPencilRow t κ η) (cols : ν ≃ Fin (t+1) × I),
      (∀ j : (Fin t × κ) ⊕ η, ∃ i, rows i=Sum.inr j) →
      let A := shiftedChainPencil (t := t) (L.toLinearMap.comp W.mkQ) (L.toLinearMap.comp T)
        (L.toLinearMap.comp B) G
      (A.submatrix rows cols).det=0 := by
  classical
  intro T₀ C₀ e c I W B T H h t short split rows cols retain A
  by_contra! survive
  let R := shiftedChainVariableRows (t := t) (κ := κ) (η := η)
  let var := (Finset.univ.filter (fun i => rows i ∈ R)).card
  obtain ⟨half,zero,lead⟩ := P.first_deficient_guarded_endpoint_nullities (t := t)
    anchor origin units top tri (by omega) near G L.toLinearMap short split
  change 2*h≤g at half
  have two : 2≤t := by dsimp only [t]; omega
  have pay := P.first_deficient_full_minor_budget anchor origin units top tri (by omega) near
    G L.toLinearMap two rows cols short split.sup_eq_top survive
  change d - t + finrank K (A.map (evalRingHom (0:K))).mulVecLin.ker +
    finrank K (affineLeading A R).mulVecLin.ker ≤ var at pay
  change t ≤ finrank K (A.map (evalRingHom (0:K))).mulVecLin.ker at zero
  change t ≤ finrank K (affineLeading A R).mulVecLin.ker at lead
  have lo : d+t ≤ var := by omega
  have count : var+(t*Fintype.card κ+Fintype.card η)=Fintype.card ν := chain_row_count rows retain
  rw [Fintype.card_congr cols,Fintype.card_prod,Fintype.card_fin,Nat.add_mul,one_mul] at count
  have eqκ : Fintype.card κ+g=Fintype.card I := by
    have dB := (P.first_deficient_prefix_kernel tri origin top (by omega) near short).2
    have onto := (P.first_deficient_prefix_pencil tri origin top (by omega) near short).1
    change finrank K B.ker=g at dB
    have rank := B.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,dB,L.finrank_eq,finrank_fintype_fun_eq_card,
      finrank_fintype_fun_eq_card] at rank
    exact rank
  have mulκ := congrArg (fun n => t*n) eqκ
  rw [Nat.mul_add] at mulκ
  have le_width : Fintype.card I≤c-1 := by
    let r : I → Fin (c-1) := fun i => ⟨i.val.val-1,by have := i.property; omega⟩
    have inj : Function.Injective r := by
      intro i j e
      have h : i.val.val-1=j.val.val-1 := congrArg Fin.val e
      apply Subtype.ext (Fin.ext _)
      have hi := i.property.1
      have hj := j.property.1
      omega
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective r inj
  have flag := P.anchored_rows (e := 0) tri origin top
  have size := (flag.first_deficient (by omega) near short).1
  have times : t*g≤g*g := Nat.mul_le_mul_right g (Nat.sub_le _ _)
  change Fintype.card I ≤ g*g+5*g-1 at le_width
  have squares : 2*g*g=g*g+g*g := by ring
  rw [squares] at size
  omega

end RKResearch.Certified.Graded.Chronological
