module

public import RKCert.ReviewedNative.Chronological.RationalChainDecode
public import RKCert.ReviewedNative.Chronological.RationalChainLiveHead
public import RKCert.ReviewedNative.Chronological.RationalMinorSelection
public import RKCert.ReviewedNative.Chronological.RationalPencilTransfer
public import RKCert.ReviewedNative.Chronological.RationalTransferCoordinates
import RKCert.ReviewedNative.Chronological.RationalChainMovingPlane
import RKCert.ReviewedNative.Chronological.RationalEndpointBasis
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
private theorem shiftedChainPencil_live_chain_of_rational_kernel
    (Q T D : (ι → K) →ₗ[K] (κ → K)) (G : (ι → K) →ₗ[K] (η → K))
    (report : Disjoint D.ker Q.ker)
    (guarded : Disjoint (D.ker ⊓ T.ker : Submodule K (ι → K)) G.ker)
    (kernel : 1≤finrank (RatFunc K) ((shiftedChainPencil (t := t) Q T D G).map
      (algebraMap K[X] (RatFunc K))).mulVecLin.ker) :
    let H := (rationalRead D.toMatrix').ker ⊓ (rationalRead T.toMatrix').ker
    ∃ r : Fin (t+1) → ι → RatFunc K,
      (∀ i, r i∈rationalPencilKernel T.toMatrix' D.toMatrix' (i.val:K)) ∧
      (∀ i : Fin t, rationalRead Q.toMatrix' (r i.succ)=rationalRead T.toMatrix' (r i.castSucc)) ∧
      r 0∉H := by
  classical
  intro H
  let A := shiftedChainPencil (t := t) Q T D G
  obtain ⟨v,hv,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp kernel)
  let r : Fin (t+1) → ι → RatFunc K := fun i j => v (i,j)
  obtain ⟨prim,shift,guard⟩ := (shiftedChainPencil_rational_iff Q T D G r).mp hv
  have rne : r≠0 := fun eq => nz (funext fun j => congrFun (congrFun eq j.1) j.2)
  have vis : Disjoint D.toMatrix'.mulVecLin.ker Q.toMatrix'.mulVecLin.ker := by
    rwa [as_matrix_read,as_matrix_read]
  have visG : Disjoint (D.toMatrix'.mulVecLin.ker ⊓ T.toMatrix'.mulVecLin.ker :
      Submodule K (ι → K)) G.toMatrix'.mulVecLin.ker := by
    rwa [as_matrix_read,as_matrix_read,as_matrix_read]
  exact ⟨r,prim,shift,rational_chain_head_live Q.toMatrix' T.toMatrix' D.toMatrix' G.toMatrix'
    vis visG r prim shift guard rne⟩

omit [DecidableEq κ] in
private theorem rational_sampled_transfer_guards
    (Q T D : (ι → K) →ₗ[K] (κ → K))
    (visible : Disjoint D.ker Q.ker)
    (leading : Disjoint (D.ker.map T) ((D.ker ⊓ T.ker : Submodule K (ι → K)).map Q))
    (paid : finrank (RatFunc K) (rationalPencilKernel T.toMatrix' D.toMatrix' 0) ≤
      finrank K (D.ker ⊓ T.ker : Submodule K (ι → K))+t) :
    let P := rationalPencilKernel T.toMatrix' D.toMatrix' 0
    let H := (rationalRead D.toMatrix').ker ⊓ (rationalRead T.toMatrix').ker
    Disjoint D.toMatrix'.mulVecLin.ker Q.toMatrix'.mulVecLin.ker ∧
    finrank (RatFunc K) P≤finrank (RatFunc K) H+t ∧
    Disjoint (P.map (rationalRead T.toMatrix')) (H.map (rationalRead Q.toMatrix')) := by
  intro P H
  have vis : Disjoint D.toMatrix'.mulVecLin.ker Q.toMatrix'.mulVecLin.ker := by
    rwa [as_matrix_read,as_matrix_read]
  have loss : Disjoint (D.toMatrix'.mulVecLin.ker.map T.toMatrix'.mulVecLin)
      ((D.toMatrix'.mulVecLin.ker ⊓ T.toMatrix'.mulVecLin.ker : Submodule K (ι → K)).map Q.toMatrix'.mulVecLin) := by
    rwa [as_matrix_read,as_matrix_read,as_matrix_read]
  refine ⟨vis,?_,rationalPencil_disjoint_predecessor Q.toMatrix' T.toMatrix' D.toMatrix' 0 vis loss⟩
  change finrank (RatFunc K) P≤finrank (RatFunc K)
    ((rationalRead D.toMatrix').ker ⊓ (rationalRead T.toMatrix').ker : Submodule (RatFunc K) (ι → RatFunc K))+t
  rwa [rationalRead_jointKernel_finrank_eq,as_matrix_read,as_matrix_read]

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
  obtain ⟨r,prim,shift,live⟩ := shiftedChainPencil_live_chain_of_rational_kernel Q T D G visible guarded kernel
  obtain ⟨vis,cash,no_pred⟩ := rational_sampled_transfer_guards (t := t) Q T D visible leading paid
  obtain ⟨R,nzR,leR,apart,E,eq⟩ :=
    rationalPencil_invertible_transfer_of_live_chain Q.toMatrix' T.toMatrix' D.toMatrix' r prim shift live cash vis no_pred
  obtain ⟨pos,U,M,inj,range,unit,pencil,transfer⟩ :=
    rationalPencil_transfer_coordinates Q.toMatrix' T.toMatrix' D.toMatrix' 1 R nzR leR E eq
  exact ⟨_,U,M,pos,inj,unit,range.symm ▸ apart,pencil,transfer⟩

omit [DecidableEq κ] [DecidableEq η] in
/-- The actual paid rational kernel supplies its moving plane and
literal final coordinate equivalence before a gauge is chosen. -/
theorem shiftedChainPencil_moving_plane_with_final_equiv_of_rational_kernel
    (Q T D : (ι → K) →ₗ[K] (κ → K)) (G : (ι → K) →ₗ[K] (η → K))
    (visible : Disjoint D.ker Q.ker)
    (guarded : IsCompl G.ker (D.ker ⊓ T.ker : Submodule K (ι → K)))
    (leading : Disjoint (D.ker.map T) ((D.ker ⊓ T.ker : Submodule K (ι → K)).map Q))
    (paid : finrank (RatFunc K) (rationalPencilKernel T.toMatrix' D.toMatrix' 0) ≤
      finrank K (D.ker ⊓ T.ker : Submodule K (ι → K))+t)
    (kernel : 1≤finrank (RatFunc K) ((shiftedChainPencil (t := t) Q T D G).map
      (algebraMap K[X] (RatFunc K))).mulVecLin.ker) :
    let E := ((shiftedChainPencil (t := t) Q T D G).map (algebraMap K[X] (RatFunc K))).mulVecLin.ker
    ∃ R : Submodule (RatFunc K) (ι → RatFunc K),
      R≠⊥ ∧ R≤rationalPencilKernel T.toMatrix' D.toMatrix' 0 ∧
      Disjoint ((rationalRead D.toMatrix').ker ⊓ (rationalRead T.toMatrix').ker) R ∧
      (∃ move : R ≃ₗ[RatFunc K] R.map (parameterShiftVec ι (1:K)),
        ∀ v : R, rationalRead Q.toMatrix' (move v)=rationalRead T.toMatrix' v) ∧
      ∃ last : E ≃ₗ[RatFunc K] R.map (parameterShiftVec ι (t:K)),
        ∀ v : E, (last v : ι → RatFunc K)=fun i => v.val (Fin.last t,i) := by
  classical
  intro E
  obtain ⟨r,prim,shift,live⟩ := shiftedChainPencil_live_chain_of_rational_kernel Q T D G visible
    guarded.disjoint.symm kernel
  obtain ⟨_,cash,no_pred⟩ := rational_sampled_transfer_guards (t := t) Q T D visible leading paid
  let u (i : ℕ) := if h : i<t+1 then r ⟨i,h⟩ else 0
  have primitive (i : ℕ) (hi : i≤t) :
      u i∈rationalPencilKernel T.toMatrix' D.toMatrix' (i:K) := by
    simpa only [u,dite_eq_left (Nat.lt_succ_of_le hi)] using prim ⟨i,Nat.lt_succ_of_le hi⟩
  have step (i : ℕ) (ih : i<t) :
      rationalRead Q.toMatrix' (u (i+1)) = rationalRead T.toMatrix' (u i) := by
    let j : Fin t := ⟨i,ih⟩
    have next : u (i+1)=r j.succ := by
      simp only [u,dite_eq_left (Nat.succ_lt_succ ih)]
      exact congrArg r (Fin.ext rfl)
    have now : u i=r j.castSucc := by
      simp only [u,dite_eq_left (Nat.lt_succ_of_lt ih)]
      exact congrArg r (Fin.ext rfl)
    rw [next,now]
    exact shift j
  have liveU : u 0 ∉ (rationalRead D.toMatrix').ker ⊓ (rationalRead T.toMatrix').ker := by
    rw [show u 0=r 0 by exact dite_eq_left (Nat.zero_lt_succ t)]
    exact live
  have guard : IsCompl (rationalRead G.toMatrix').ker
      ((rationalRead D.toMatrix').ker ⊓ (rationalRead T.toMatrix').ker) := by
    apply rationalRead_guard_complement
    rwa [as_matrix_read,as_matrix_read,as_matrix_read]
  exact rationalPencil_moving_plane_with_final_equiv Q T D G u primitive step visible liveU cash no_pred guard

omit [DecidableEq κ] [DecidableEq η] in
/-- When the initial guard is a complement of the dead space, the
same paid transfer may be chosen with the exact final basis of the
entire rational chain kernel. -/
theorem shiftedChainPencil_matrix_transfer_with_final_basis_of_rational_kernel
    (Q T D : (ι → K) →ₗ[K] (κ → K)) (G : (ι → K) →ₗ[K] (η → K))
    (visible : Disjoint D.ker Q.ker)
    (guarded : IsCompl G.ker (D.ker ⊓ T.ker : Submodule K (ι → K)))
    (leading : Disjoint (D.ker.map T) ((D.ker ⊓ T.ker : Submodule K (ι → K)).map Q))
    (paid : finrank (RatFunc K) (rationalPencilKernel T.toMatrix' D.toMatrix' 0) ≤
      finrank K (D.ker ⊓ T.ker : Submodule K (ι → K))+t)
    (kernel : 1≤finrank (RatFunc K) ((shiftedChainPencil (t := t) Q T D G).map
      (algebraMap K[X] (RatFunc K))).mulVecLin.ker) :
    let E := ((shiftedChainPencil (t := t) Q T D G).map (algebraMap K[X] (RatFunc K))).mulVecLin.ker
    ∃ (r : ℕ) (U : Matrix ι (Fin r) (RatFunc K)) (M : Matrix (Fin r) (Fin r) (RatFunc K)),
      0<r ∧ Function.Injective U.mulVecLin ∧ IsUnit M ∧
      Disjoint ((rationalRead D.toMatrix').ker ⊓ (rationalRead T.toMatrix').ker)
        (LinearMap.range U.mulVecLin) ∧
      (∀ j, (fun i => U i j) ∈ rationalPencilKernel T.toMatrix' D.toMatrix' 0) ∧
      (Q.toMatrix'.map (algebraMap K (RatFunc K)) * U.map (parameterShift (1:K)) * M =
        T.toMatrix'.map (algebraMap K (RatFunc K)) * U) ∧
      ∃ V : Matrix (Fin (t+1) × ι) (Fin r) (RatFunc K),
        LinearMap.range V.mulVecLin=E ∧
        V.submatrix (fun i => (Fin.last t,i)) id=U.map (parameterShift (t:K)) := by
  classical
  intro E
  obtain ⟨R,nzR,leR,apart,⟨move,eq⟩,⟨last,literal⟩⟩ :=
    shiftedChainPencil_moving_plane_with_final_equiv_of_rational_kernel Q T D G visible guarded leading paid kernel
  obtain ⟨pos,U,M,inj,range,unit,pencil,transfer⟩ :=
    rationalPencil_transfer_coordinates Q.toMatrix' T.toMatrix' D.toMatrix' 1 R nzR leR move eq
  have finalRange : LinearMap.range (U.map (parameterShift (t:K))).mulVecLin=
      R.map (parameterShiftVec ι (t:K)) := by
    rw [parameterShift_matrix_range,range]
  refine ⟨_,U,M,pos,inj,unit,range.symm ▸ apart,pencil,transfer,?_⟩
  exact lift_matrix_basis_through_coordinate_read E _ (fun i => (Fin.last t,i)) last literal
    (U.map (parameterShift (t:K))) finalRange

end RKResearch.Certified.Graded.Chronological
