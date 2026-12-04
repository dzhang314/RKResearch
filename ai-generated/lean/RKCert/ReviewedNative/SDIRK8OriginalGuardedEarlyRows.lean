module

public import RKCert.ReviewedNative.SDIRK8GuardedOneEarlyMatrix
public import RKCert.ReviewedNative.SDIRK8GuardedTwoEarlyMatrix
public import RKCert.ReviewedNative.SDIRK8SingleVerticalGuardedClocks
public import RKCert.ReviewedNative.SDIRK8SingleVerticalReconstructedSquare
import Mathlib.Algebra.Field.ZMod

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.RegularMatrix
open Polynomial IntegerPolyRootReplay ScalarFibreReduction ScalarFibreReduction.Guarded GradedPathHeight ShiftedWords
local notation "val" => IntegerPolyRootReplay.eval
variable {K : Type*} [Field K] [CharZero K]

def Physical (D : ZP) (res : Matrix (Fin 4) (Fin 5) ZP) (g : K) (M : Matrix (Fin 5) (Fin 5) K) : Prop :=
  let f:=Guarded.point g
  let q:=Guarded.reduction (ZMod 1009) D
  ∀i j,Presented f q (M (Fin.castSucc i) j) (val (res i j) (q X))

open Graded.VerticalSexticProjection.One in
set_option maxRecDepth 8192 in
theorem rootOne (g t a x : K) (ng : g≠0) (root : val diagonal g=0)
    (h : FibreClock.PhysicalOne g (t/g) a x) :
    Physical diagonal FibreOne.RegularRows.earlyValues g (Fifth.reconstructed dataOne g t a x):=by
  let _ : Fact (Nat.Prime 1009):=⟨by decide⟩
  let B:=from_diagonal (S:=ZMod 1009) 1009 diagonal diagonal.dropLast 13237548286199430907720060496215524342923301372696366101299200000000000000000 (by decide)
    (by decide) (by decide) (by decide) g root
  have e:=FibreOne.RegularRows.early_matrix B t a ng h.1 h.2.1
  intro i j
  have k:=congrFun (congrFun (early_eq dataOne g t a x) i) j
  change Fifth.reconstructed dataOne g t a x (Fin.castSucc i) j=early g t a i j at k
  rw [k]
  exact e i j

abbrev PhysicalOne (g : K) (M : Matrix (Fin 5) (Fin 5) K):=Physical Graded.VerticalSexticProjection.One.diagonal FibreOne.RegularRows.earlyValues g M

open Graded.VerticalSexticProjection.Two in
set_option maxRecDepth 8192 in
theorem rootTwo (g t a x : K) (ng : g≠0) (root : val diagonal g=0)
    (h : FibreClock.PhysicalTwo g (t/g) a x) :
    Physical diagonal FibreTwo.RegularRows.earlyValues g (Fifth.reconstructed dataTwo g t a x):=by
  let _ : Fact (Nat.Prime 1009):=⟨by decide⟩
  let B:=from_diagonal (S:=ZMod 1009) 1009 diagonal diagonal.dropLast 29408883586811190592054681049613841042997048770560000000000000000 (by decide)
    (by decide) (by decide) (by decide) g root
  have e:=FibreTwo.RegularRows.early_matrix B t a ng h.1 h.2.1
  intro i j
  have k:=congrFun (congrFun (early_eq dataTwo g t a x) i) j
  change Fifth.reconstructed dataTwo g t a x (Fin.castSucc i) j=early g t a i j at k
  rw [k]
  exact e i j

abbrev PhysicalTwo (g : K) (M : Matrix (Fin 5) (Fin 5) K):=Physical Graded.VerticalSexticProjection.Two.diagonal FibreTwo.RegularRows.earlyValues g M

variable {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem original_guarded_early_rows (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (walk : ∃j,Steps (edgeMatrix A g) b 9 j) :
    ∃F : Frame A b g,F.Ends ∧
      (F.t=g → PhysicalOne g (F.rearChain.prefixMatrix b)) ∧
      (F.u=g → PhysicalOne g (F.frontChain.prefixMatrix 1)) ∧
      (F.t=2*g → PhysicalTwo g (F.rearChain.prefixMatrix b)) ∧
      (F.u=2*g → PhysicalTwo g (F.frontChain.prefixMatrix 1)):=by
  obtain ⟨F,ef,r₁,f₁,r₂,f₂⟩:=Fifth.original_reconstructed_square o w lo ng hd walk
  obtain ⟨J,_,a₁,b₁,a₂,b₂⟩:=FibreClock.original_guarded_clocks o w lo ng hd walk
  rw [Frame.unique_original_frame J F] at a₁ b₁ a₂ b₂
  obtain ⟨J,_,c₁,d₁,c₂,d₂⟩:=actual_single_vertical_spectrum o w lo ng hd walk
  rw [Frame.unique_original_frame J F] at c₁ d₁ c₂ d₂
  refine ⟨F,ef,?_,?_,?_,?_⟩
  · intro h
    rw [(r₁ h).1]
    exact rootOne _ _ _ _ ng (c₁ h).2 (a₁ h)
  · intro h
    rw [(f₁ h).1]
    exact rootOne _ _ _ _ ng (d₁ h).2 (b₁ h)
  · intro h
    rw [(r₂ h).1]
    exact rootTwo _ _ _ _ ng (c₂ h).2 (a₂ h)
  · intro h
    rw [(f₂ h).1]
    exact rootTwo _ _ _ _ ng (d₂ h).2 (b₂ h)

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.RegularMatrix
