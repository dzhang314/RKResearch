module

public import RKCert.ReviewedNative.SDIRK8ReconstructedSquareClocks
public import RKCert.ReviewedNative.SDIRK8NineUniqueOriginalFrame
import Mathlib.Tactic.FinCases

@[expose] public section

/-! The early strict matrix of every original tableau on each singly
vertical chart equals the scalar reconstruction, and the determinant
of that explicit matrix is zero. This does not yet identify a modular
nonzero projective representative with this scalar expression. -/
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.Fifth
open CausalFour GradedPathHeight ShiftedWords
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

def OrdinaryReconstruction (F : Frame A b g) (d : CellData) : Prop :=
  let a:=nodes A (F.spine.node 3)
  let x:=nodes A (F.spine.node 4)
  F.frontChain.prefixMatrix 1=reconstructed d g F.t a x ∧ computedDet d g F.t a x=0

def SignedReconstruction (F : Frame A b g) (d : CellData) : Prop :=
  let a:=1-nodes A (F.spine.node 6)
  let x:=1-nodes A (F.spine.node 5)
  F.rearChain.prefixMatrix b=reconstructed d g F.u a x ∧ computedDet d g F.u a x=0

theorem original_reconstructed_square (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (walk : ∃j,Steps (edgeMatrix A g) b 9 j) :
    ∃F : Frame A b g,F.Ends ∧ (F.t=g → SignedReconstruction F dataOne) ∧
      (F.u=g → OrdinaryReconstruction F dataOne) ∧ (F.t=2*g → SignedReconstruction F dataTwo) ∧
      (F.u=2*g → OrdinaryReconstruction F dataTwo):=by
  obtain ⟨F,e,r₁,f₁,r₂,f₂⟩:=actual_single_vertical_fifth o w lo ng hd walk
  obtain ⟨J,_,early⟩:=actual_single_vertical_taps o w lo ng hd walk
  rw [Frame.unique_original_frame J F] at early
  obtain ⟨J,_,r₄,f₄⟩:=actual_single_vertical_fourth_taps o w lo ng hd walk
  rw [Frame.unique_original_frame J F] at r₄ f₄
  obtain ⟨J,_,weights⟩:=five_original_weights o w lo ng hd walk
  rw [Frame.unique_original_frame J F] at weights
  obtain ⟨J,_,flaw,rlaw⟩:=FiveCoordinate.Local.original_local_laws o w lo ng hd walk
  rw [Frame.unique_original_frame J F] at flaw rlaw
  have front (d : CellData) (side : F.u=g ∨ F.u=2*g) (f : FrontRegular F d) : OrdinaryReconstruction F d:=by
    have mat:=front_matrix F o lo ng hd e d (early (Or.inr (Or.inr side))).2.1 (f₄ side) f
    refine ⟨mat,?_⟩
    rw [mat,front_clocks F e] at flaw
    exact flaw
  have rear (d : CellData) (side : F.t=g ∨ F.t=2*g) (r : RearRegular F d) : SignedReconstruction F d:=by
    have se : F.t=g ∨ F.t=2*g ∨ F.u=g ∨ F.u=2*g:=side.elim Or.inl (fun z=>Or.inr (Or.inl z))
    obtain ⟨h₅,h₆,h₇,h₈,h₉⟩:=weights side
    have live (i : Fin 5) : b (firstFive F.rearSites i)≠0:=by
      fin_cases i
      · exact h₉
      · exact h₈
      · exact h₇
      · exact h₆
      · exact h₅
    have mat:=rear_matrix F o lo ng hd e d live (early se).2.2 (r₄ side).2 r
    have det:=rlaw side
    rw [mat,rear_clocks F o lo ng hd e] at det
    exact ⟨mat,det⟩
  exact ⟨F,e,fun a=>rear dataOne (Or.inl a) (r₁ a),fun a=>front dataOne (Or.inl a) (f₁ a),
    fun a=>rear dataTwo (Or.inr a) (r₂ a),fun a=>front dataTwo (Or.inr a) (f₂ a)⟩

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.Fifth
