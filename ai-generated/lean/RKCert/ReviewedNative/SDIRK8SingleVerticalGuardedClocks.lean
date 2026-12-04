module

public import RKCert.ReviewedNative.SDIRK8GuardedOneClockA
public import RKCert.ReviewedNative.SDIRK8GuardedOneClockX
public import RKCert.ReviewedNative.SDIRK8GuardedTwoClockA
public import RKCert.ReviewedNative.SDIRK8GuardedTwoClockX
public import RKCert.ReviewedNative.SDIRK8SingleVerticalOriginalFifth
public import RKCert.ReviewedNative.SDIRK8NineUniqueOriginalFrame
import Mathlib.Algebra.Field.ZMod

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreClock
open Polynomial IntegerPolyRootReplay IntegerPolyRootReplay.Packing ScalarFibreReduction ScalarFibreReduction.Guarded
open GradedPathHeight ShiftedWords
local notation "val" => IntegerPolyRootReplay.eval

variable {K : Type*} [Field K] [CharZero K]

def PhysicalClocks (D v₀ a₀ x₀ : ZP) (g v a x : K) : Prop :=
  let f:=Guarded.point g
  let q:=Guarded.reduction (ZMod 1009) D
  Presented f q v (val v₀ (q X)) ∧ Presented f q a (val a₀ (q X)) ∧ Presented f q x (val x₀ (q X))

open Graded.VerticalSexticProjection.One in
set_option maxRecDepth 8192 in
theorem rootOne (g v a x : K) (roots : ∀i,Bivariate.value g v (forms i)=0) (root : val diagonal g=0)
    (fourth : FourthAbscissa dataOne g v a) (fifth : Fifth.den dataOne g v*x=Fifth.num dataOne g v) :
    PhysicalClocks diagonal FibreOne.oppositeValue FibreOne.aResidue FibreOne.xResidue g v a x:=by
  let _ : Fact (Nat.Prime 1009):=⟨by decide⟩
  let B:=from_diagonal (S:=ZMod 1009) 1009 diagonal diagonal.dropLast 13237548286199430907720060496215524342923301372696366101299200000000000000000 (by decide)
    (by decide) (by decide) (by decide) g root
  have hr:=FibreOne.actual_ratio B v roots root
  exact ⟨hr,FibreOne.fourth_value B v a hr fourth,FibreOne.fifth_value B v x hr fifth⟩

open Graded.VerticalSexticProjection.Two in
set_option maxRecDepth 8192 in
theorem rootTwo (g v a x : K) (roots : ∀i,Bivariate.value g v (forms i)=0) (root : val diagonal g=0)
    (fourth : FourthAbscissa dataTwo g v a) (fifth : Fifth.den dataTwo g v*x=Fifth.num dataTwo g v) :
    PhysicalClocks diagonal FibreTwo.oppositeValue FibreTwo.aResidue FibreTwo.xResidue g v a x:=by
  let _ : Fact (Nat.Prime 1009):=⟨by decide⟩
  let B:=from_diagonal (S:=ZMod 1009) 1009 diagonal diagonal.dropLast 29408883586811190592054681049613841042997048770560000000000000000 (by decide)
    (by decide) (by decide) (by decide) g root
  have hr:=FibreTwo.actual_ratio B v roots root
  exact ⟨hr,FibreTwo.fourth_value B v a hr fourth,FibreTwo.fifth_value B v x hr fifth⟩

abbrev PhysicalOne (g v a x : K):=PhysicalClocks Graded.VerticalSexticProjection.One.diagonal
  FibreOne.oppositeValue FibreOne.aResidue FibreOne.xResidue g v a x
abbrev PhysicalTwo (g v a x : K):=PhysicalClocks Graded.VerticalSexticProjection.Two.diagonal
  FibreTwo.oppositeValue FibreTwo.aResidue FibreTwo.xResidue g v a x

variable {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem original_guarded_clocks (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (walk : ∃j,Steps (edgeMatrix A g) b 9 j) :
    ∃F : Frame A b g,F.Ends ∧
      (F.t=g → PhysicalOne g (F.u/g) (1-nodes A (F.spine.node 6)) (1-nodes A (F.spine.node 5))) ∧
      (F.u=g → PhysicalOne g (F.t/g) (nodes A (F.spine.node 3)) (nodes A (F.spine.node 4))) ∧
      (F.t=2*g → PhysicalTwo g (F.u/g) (1-nodes A (F.spine.node 6)) (1-nodes A (F.spine.node 5))) ∧
      (F.u=2*g → PhysicalTwo g (F.t/g) (nodes A (F.spine.node 3)) (nodes A (F.spine.node 4))):=by
  obtain ⟨F,e,r₁,f₁,r₂,f₂⟩:=Fifth.actual_single_vertical_fifth o w lo ng hd walk
  obtain ⟨J,_,a₁,b₁,a₂,b₂⟩:=actual_single_vertical_fourth o w lo ng hd walk
  rw [Frame.unique_original_frame J F] at a₁ b₁ a₂ b₂
  obtain ⟨J,_,c₁,d₁,c₂,d₂⟩:=actual_single_vertical_spectrum o w lo ng hd walk
  rw [Frame.unique_original_frame J F] at c₁ d₁ c₂ d₂
  exact ⟨F,e,fun h=>rootOne _ _ _ _ (c₁ h).1 (c₁ h).2 (a₁ h) (r₁ h).1.1,
    fun h=>rootOne _ _ _ _ (d₁ h).1 (d₁ h).2 (b₁ h) (f₁ h).1.1,
    fun h=>rootTwo _ _ _ _ (c₂ h).1 (c₂ h).2 (a₂ h) (r₂ h).1.1,
    fun h=>rootTwo _ _ _ _ (d₂ h).1 (d₂ h).2 (b₂ h) (f₂ h).1.1⟩

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreClock
