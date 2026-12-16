module

public import RKCert.ReviewedNative.Chronological.RationalChainDecode
public import RKCert.ReviewedNative.Chronological.RationalChainLiveHead
public import RKCert.ReviewedNative.Chronological.RationalMinorSelection
public import RKCert.ReviewedNative.Chronological.RationalPencilTransfer
public import RKCert.ReviewedNative.Chronological.RationalTransferCoordinates
import Lean.Elab.Tactic.Omega

public section

/-! # A stable transfer from paid shifted-chain samples

Retain all constant rows. The two endpoint losses and independent
sample values are paid before passing to the rational function field. -/

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix Polynomial

variable {K ι κ η : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η] {t : ℕ}

private theorem chain_variable_row_charge
    {ν : Type*} [Fintype ν] (rows : ν ↪ ChainPencilRow t κ η)
    (retain : ∀ j : (Fin t × κ) ⊕ η, ∃ i, rows i=Sum.inr j) :
    let R := shiftedChainVariableRows (t := t) (κ := κ) (η := η)
    (Finset.univ.filter (fun i => rows i∈R)).card + (t*Fintype.card κ+Fintype.card η) ≤
      Fintype.card ν := by
  classical
  intro R
  choose f hf using retain
  let F : ((Fin t × κ) ⊕ η) ↪ ν :=
    ⟨f,fun j k e => Sum.inr_injective ((hf j).symm.trans ((congrArg rows e).trans (hf k)))⟩
  have sub : Finset.univ.map F ⊆ Finset.univ.filter (fun i => rows i∉R) := by
    rintro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    change rows (f j)∉R
    rw [hf]
    rintro h
    obtain ⟨_,_,eq⟩ := Finset.mem_map.mp h
    cases eq
  have count := Finset.card_le_card sub
  rw [Finset.card_map,Finset.card_univ,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at count
  exact (Nat.add_le_add_left count _).trans_eq
    ((Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => rows i ∈ R)).trans Finset.card_univ)

/-- Singular genuine samples and distinct zero/infinity charges
force a nonzero rational whole kernel if they exceed the maximum
number of chosen variable rows. Constant shift and head rows
are retained without changing their degree grade. -/
theorem shiftedChainPencil_rational_kernel_of_paid_samples
    (Q T D : (ι → K) →ₗ[K] (κ → K)) (G : (ι → K) →ₗ[K] (η → K))
    (ontoQ : Function.Surjective Q) (ontoG : Function.Surjective G)
    (S : Finset K) (nonzero : 0∉S) {z inf : ℕ}
    (cost : Fintype.card (Fin (t+1) × ι) <
      S.card+z+inf+(t*Fintype.card κ+Fintype.card η)) :
    let A := shiftedChainPencil (t := t) Q T D G
    let R := shiftedChainVariableRows (t := t) (κ := κ) (η := η)
    (∀ a∈S, 1≤finrank K (A.map (evalRingHom a)).mulVecLin.ker) →
    z≤finrank K (A.map (evalRingHom (0:K))).mulVecLin.ker →
    inf≤finrank K (affineLeading A R).mulVecLin.ker →
    1≤finrank (RatFunc K) (A.map (algebraMap (Polynomial K) (RatFunc K))).mulVecLin.ker := by
  classical
  intro A R sample zero lead
  apply Nat.pos_of_ne_zero
  intro null
  have inj := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp null)
  let seed : (Fin t × κ ⊕ η) ↪ ChainPencilRow t κ η := ⟨Sum.inr,Sum.inr_injective⟩
  have deg (i j) : (A (seed i) j).natDegree≤0 := by
    have q := shiftedChainPencil_affine Q T D G (seed i) j
    have off : seed i∉R := by
      rintro h
      obtain ⟨_,_,eq⟩ := Finset.mem_map.mp h
      cases eq
    change (A (seed i) j).natDegree ≤ (if seed i∈R then 1 else 0) at q
    simpa only [off,ite_false] using q
  have onto := shiftedChainPencil_constant_onto (t := t) Q T D G 0 ontoQ ontoG
  obtain ⟨rows,retain,nz⟩ := exists_polynomial_minor_retaining_constant_rows A seed deg onto inj
  let V := (Finset.univ.filter (fun i => rows i∈R)).card
  have affine := shiftedChainPencil_minor_budget Q T D G (insert 0 S) rows
    (Equiv.refl (Fin (t+1) × ι)).toEmbedding nz
  change (∑ a∈insert 0 S, (finrank K (A.map (evalRingHom a)).mulVecLin.ker -
    (Fintype.card (Fin (t+1) × ι)-Fintype.card (Fin (t+1) × ι)))) +
    (finrank K (affineLeading A R).mulVecLin.ker -
      (Fintype.card (Fin (t+1) × ι)-Fintype.card (Fin (t+1) × ι))) ≤ V at affine
  simp only [Nat.sub_self,Nat.sub_zero,Finset.sum_insert nonzero] at affine
  have sam : S.card≤∑ a∈S,finrank K (A.map (evalRingHom a)).mulVecLin.ker := by
    simpa only [Finset.sum_const,smul_eq_mul,mul_one] using Finset.sum_le_sum sample
  have count := chain_variable_row_charge rows retain
  change V+(t*Fintype.card κ+Fintype.card η)≤Fintype.card (Fin (t+1) × ι) at count
  omega

private theorem as_matrix_read {F ι η : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (f : (ι → F) →ₗ[F] (η → F)) : f.toMatrix'.mulVecLin=f :=
  LinearMap.ext fun v => LinearMap.toMatrix'_mulVec f v

omit [DecidableEq κ] [DecidableEq η] in
/-- Convert a paid guarded rational chain to a positive-width
invertible rational matrix transfer. The input retains the literal
head, leading no-predecessor intersection and pencil rank budget. -/
theorem shiftedChainPencil_matrix_transfer_of_rational_kernel
    (Q T D : (ι → K) →ₗ[K] (κ → K)) (G : (ι → K) →ₗ[K] (η → K))
    (visible : Disjoint D.ker Q.ker)
    (guarded : Disjoint (D.ker ⊓ T.ker : Submodule K (ι → K)) G.ker)
    (leading : Disjoint (D.ker.map T) ((D.ker ⊓ T.ker : Submodule K (ι → K)).map Q))
    (paid : finrank (RatFunc K) (rationalPencilKernel T.toMatrix' D.toMatrix' 0) ≤
      finrank K (D.ker ⊓ T.ker : Submodule K (ι → K))+t)
    (kernel : 1≤finrank (RatFunc K) ((shiftedChainPencil (t := t) Q T D G).map
      (algebraMap (Polynomial K) (RatFunc K))).mulVecLin.ker) :
    ∃ (r : ℕ) (U : Matrix ι (Fin r) (RatFunc K)) (M : Matrix (Fin r) (Fin r) (RatFunc K)),
      0<r ∧ Function.Injective U.mulVecLin ∧ IsUnit M ∧
      Disjoint ((rationalRead D.toMatrix').ker ⊓ (rationalRead T.toMatrix').ker)
        (LinearMap.range U.mulVecLin) ∧
      (∀ j, (fun i => U i j) ∈ rationalPencilKernel T.toMatrix' D.toMatrix' 0) ∧
      Q.toMatrix'.map (algebraMap K (RatFunc K)) * U.map (parameterShift (1:K)) * M =
        T.toMatrix'.map (algebraMap K (RatFunc K)) * U := by
  classical
  let A := shiftedChainPencil (t := t) Q T D G
  let Q' := Q.toMatrix'
  let T' := T.toMatrix'
  let D' := D.toMatrix'
  let G' := G.toMatrix'
  obtain ⟨v,hv,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp kernel)
  let r : Fin (t+1) → ι → RatFunc K := fun i j => v (i,j)
  have inA : (fun j : Fin (t+1) × ι => r j.1 j.2)∈
      (A.map (algebraMap (Polynomial K) (RatFunc K))).mulVecLin.ker := hv
  obtain ⟨prim,shift,guard⟩ := (shiftedChainPencil_rational_iff Q T D G r).mp inA
  have rne : r≠0 := fun eq => nz (funext fun j => congrFun (congrFun eq j.1) j.2)
  have vis : Disjoint D'.mulVecLin.ker Q'.mulVecLin.ker := by
    change Disjoint D.toMatrix'.mulVecLin.ker Q.toMatrix'.mulVecLin.ker
    rwa [as_matrix_read,as_matrix_read]
  have visG : Disjoint (D'.mulVecLin.ker ⊓ T'.mulVecLin.ker :
      Submodule K (ι → K)) G'.mulVecLin.ker := by
    change Disjoint (D.toMatrix'.mulVecLin.ker ⊓ T.toMatrix'.mulVecLin.ker :
      Submodule K (ι → K)) G.toMatrix'.mulVecLin.ker
    rwa [as_matrix_read,as_matrix_read,as_matrix_read]
  have loss : Disjoint (D'.mulVecLin.ker.map T'.mulVecLin)
      ((D'.mulVecLin.ker ⊓ T'.mulVecLin.ker : Submodule K (ι → K)).map Q'.mulVecLin) := by
    change Disjoint (D.toMatrix'.mulVecLin.ker.map T.toMatrix'.mulVecLin)
      ((D.toMatrix'.mulVecLin.ker ⊓ T.toMatrix'.mulVecLin.ker : Submodule K (ι → K)).map Q.toMatrix'.mulVecLin)
    rwa [as_matrix_read,as_matrix_read,as_matrix_read]
  have cash : finrank (RatFunc K) (rationalPencilKernel T' D' 0) ≤
      finrank (RatFunc K) ((rationalRead D').ker ⊓ (rationalRead T').ker :
        Submodule (RatFunc K) (ι → RatFunc K))+t := by
    rw [rationalRead_jointKernel_finrank_eq]
    change _≤finrank K (D.toMatrix'.mulVecLin.ker ⊓ T.toMatrix'.mulVecLin.ker :
      Submodule K (ι → K))+t
    rwa [as_matrix_read,as_matrix_read]
  have live := rational_chain_head_live Q' T' D' G' vis visG r prim shift guard rne
  have no_pred := rationalPencil_disjoint_predecessor Q' T' D' 0 vis loss
  obtain ⟨R,nzR,leR,apart,E,eq⟩ :=
    rationalPencil_invertible_transfer_of_live_chain Q' T' D' r prim shift live cash vis no_pred
  obtain ⟨pos,U,M,inj,range,unit,pencil,transfer⟩ :=
    rationalPencil_transfer_coordinates Q' T' D' 1 R nzR leR E eq
  exact ⟨_,U,M,pos,inj,unit,range.symm ▸ apart,pencil,transfer⟩

end RKResearch.Certified.Graded.Chronological
