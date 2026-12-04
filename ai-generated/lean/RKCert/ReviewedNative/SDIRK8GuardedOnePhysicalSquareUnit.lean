module

public import RKCert.ReviewedNative.SDIRK8GuardedOneSquareUnit
public import RKCert.ReviewedNative.SDIRK8GuardedOneCompleteMatrix
public import RKCert.ReviewedNative.SDIRK8SquareResidueTransport
public import RKCert.ReviewedNative.SDIRK8SingleVerticalGuardedClocks
public import RKCert.ReviewedNative.SDIRK8SingleVerticalReconstructedSquare
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreOne.GuardedInverse
open Polynomial IntegerPolyRootReplay ScalarFibreReduction ScalarFibreReduction.Guarded
open Graded.VerticalSexticProjection.One GuardedSquare
local notation "val" => IntegerPolyRootReplay.eval

theorem presented_square {A K Q : Type*} [CommRing A] [Field K] [CommRing Q] {f : A→+*K} {q : A→+*Q}
    (B : Context 1009 diagonal f q) (t a x : K) (ng : B.physical≠0)
    (pv : Presented f q (t/B.physical) (val oppositeValue B.residue))
    (pa : Presented f q a (val aResidue B.residue)) (px : Presented f q x (val xResidue B.residue)) :
    let u:=fun i=>val (input i) B.residue
    Presented f q (Fifth.computedDet dataOne B.physical t a x)
      (FiveCoordinate.Local.ringMatrix (u 0) (strict u) (clocks u)).det:=by
  let u:=fun i=>val (input i) B.residue
  change Presented f q (Fifth.computedDet dataOne B.physical t a x) (FiveCoordinate.Local.ringMatrix (u 0) (strict u) (clocks u)).det
  have e:=LateRows.full_matrix B t a x ng pv pa px
  have eq : (fun i j=>val (LateRows.fullValues i j) B.residue)=strict u:=by
    funext i j
    fin_cases i <;> fin_cases j <;> rfl
  have pm (i j : Fin 5) : Presented f q (Fifth.reconstructed dataOne B.physical t a x i j) (strict u i j):=by
    rw [←eq]
    exact e i j
  have gg : Presented f q B.physical (u 0):=B.indeterminate
  have pt : Presented f q t (u 1):=RegularRows.early_matrix B t a ng pv pa 1 0
  have two : Presented f q (2:K) (2:Q):=by simpa only [map_ofNat] using Presented.of_source f q (2:A)
  have cs (i : Fin 5) : Presented f q (Fifth.fiveClocks B.physical t a x i) (clocks u i):=by
    fin_cases i
    · exact gg
    · exact gg.add pt
    · exact gg.add (two.mul pt)
    · exact pa
    · exact px
  rw [Fifth.computedDet,FiveCoordinate.Local.ring_agrees]
  exact FiveCoordinate.Local.square_presentation _ _ _ _ gg pm cs

set_option maxRecDepth 8192 in
theorem actual_nonzero {K : Type*} [Field K] [CharZero K] (g t a x : K) (ng : g≠0)
    (root : val diagonal g=0) (h : FibreClock.PhysicalOne g (t/g) a x) : Fifth.computedDet dataOne g t a x≠0:=by
  let _ : Fact (Nat.Prime 1009):=⟨by decide⟩
  let B:=from_diagonal (S:=ZMod 1009) 1009 diagonal diagonal.dropLast 13237548286199430907720060496215524342923301372696366101299200000000000000000 (by decide) (by decide) (by decide) (by decide) g root
  have e:=presented_square B t a x ng h.1 h.2.1 h.2.2
  exact e.ne_zero_of_isUnit B.reflects (matrix_is_unit B.residue (by simpa only [Int.cast_ofNat] using B.characteristic) B.vanishes)

open GradedPathHeight ShiftedWords in
theorem exclude_original {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K}
    {b : Fin s→K} {g : K} (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (walk : ∃j,Steps (edgeMatrix A g) b 9 j) :
    ∀J : Frame A b g,J.t≠g ∧ J.u≠g:=by
  obtain ⟨F,_,r,f,_,_⟩:=Fifth.original_reconstructed_square o w lo ng hd walk
  obtain ⟨J,_,a0,b0,_,_⟩:=FibreClock.original_guarded_clocks o w lo ng hd walk
  rw [Frame.unique_original_frame J F] at a0 b0
  obtain ⟨J,_,c0,d0,_,_⟩:=actual_single_vertical_spectrum o w lo ng hd walk
  rw [Frame.unique_original_frame J F] at c0 d0
  intro J
  rw [Frame.unique_original_frame J F]
  exact ⟨fun h=>actual_nonzero _ _ _ _ ng (c0 h).2 (a0 h) (r h).2,
    fun h=>actual_nonzero _ _ _ _ ng (d0 h).2 (b0 h) (f h).2⟩

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreOne.GuardedInverse
