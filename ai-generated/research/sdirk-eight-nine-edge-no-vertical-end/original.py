from pathlib import Path
import sys
import inverse as I
def write(nn,dst):
 ns='RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.Fibre'+nn+'.GuardedInverse'
 D=I.data(I.ROOT/f'SDIRK8SingularProjection{nn}Data.lean','diagonal')
 s=f'''module

public import RKCert.ReviewedNative.SDIRK8Guarded{nn}SquareUnit
public import RKCert.ReviewedNative.SDIRK8Guarded{nn}CompleteMatrix
public import RKCert.ReviewedNative.SDIRK8SquareResidueTransport
public import RKCert.ReviewedNative.SDIRK8SingleVerticalGuardedClocks
public import RKCert.ReviewedNative.SDIRK8SingleVerticalReconstructedSquare
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases

@[expose] public section
namespace {ns}
open Polynomial IntegerPolyRootReplay ScalarFibreReduction ScalarFibreReduction.Guarded
open Graded.VerticalSexticProjection.{nn} GuardedSquare
local notation "val" => IntegerPolyRootReplay.eval

theorem presented_square {{A K Q : Type*}} [CommRing A] [Field K] [CommRing Q] {{f : A→+*K}} {{q : A→+*Q}}
    (B : Context 1009 diagonal f q) (t a x : K) (ng : B.physical≠0)
    (pv : Presented f q (t/B.physical) (val oppositeValue B.residue))
    (pa : Presented f q a (val aResidue B.residue)) (px : Presented f q x (val xResidue B.residue)) :
    let u:=fun i=>val (input i) B.residue
    Presented f q (Fifth.computedDet data{nn} B.physical t a x)
      (FiveCoordinate.Local.ringMatrix (u 0) (strict u) (clocks u)).det:=by
  let u:=fun i=>val (input i) B.residue
  change Presented f q (Fifth.computedDet data{nn} B.physical t a x) (FiveCoordinate.Local.ringMatrix (u 0) (strict u) (clocks u)).det
  have e:=LateRows.full_matrix B t a x ng pv pa px
  have eq : (fun i j=>val (LateRows.fullValues i j) B.residue)=strict u:=by
    funext i j
    fin_cases i <;> fin_cases j <;> rfl
  have pm (i j : Fin 5) : Presented f q (Fifth.reconstructed data{nn} B.physical t a x i j) (strict u i j):=by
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
theorem actual_nonzero {{K : Type*}} [Field K] [CharZero K] (g t a x : K) (ng : g≠0)
    (root : val diagonal g=0) (h : FibreClock.Physical{nn} g (t/g) a x) : Fifth.computedDet data{nn} g t a x≠0:=by
  let _ : Fact (Nat.Prime 1009):=⟨by decide⟩
  let B:=from_diagonal (S:=ZMod 1009) 1009 diagonal diagonal.dropLast {D[-1]} (by decide) (by decide) (by decide) (by decide) g root
  have e:=presented_square B t a x ng h.1 h.2.1 h.2.2
  exact e.ne_zero_of_isUnit B.reflects (matrix_is_unit B.residue (by simpa only [Int.cast_ofNat] using B.characteristic) B.vanishes)

end {ns}
'''
 goal='g'if nn=='One'else'2*g'
 fields='r,f,_,_' if nn=='One'else'_,_,r,f'
 values='a0,b0,_,_' if nn=='One'else'_,_,a0,b0'
 spectra='c0,d0,_,_' if nn=='One'else'_,_,c0,d0'
 more=f'''open GradedPathHeight ShiftedWords in
theorem exclude_original {{K : Type*}} [Field K] [CharZero K] {{s : ℕ}} {{A : Matrix (Fin s) (Fin s) K}}
    {{b : Fin s→K}} {{g : K}} (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (walk : ∃j,Steps (edgeMatrix A g) b 9 j) :
    ∀J : Frame A b g,J.t≠{goal} ∧ J.u≠{goal}:=by
  obtain ⟨F,_,{fields}⟩:=Fifth.original_reconstructed_square o w lo ng hd walk
  obtain ⟨J,_,{values}⟩:=FibreClock.original_guarded_clocks o w lo ng hd walk
  rw [Frame.unique_original_frame J F] at a0 b0
  obtain ⟨J,_,{spectra}⟩:=actual_single_vertical_spectrum o w lo ng hd walk
  rw [Frame.unique_original_frame J F] at c0 d0
  intro J
  rw [Frame.unique_original_frame J F]
  exact ⟨fun h=>actual_nonzero _ _ _ _ ng (c0 h).2 (a0 h) (r h).2,
    fun h=>actual_nonzero _ _ _ _ ng (d0 h).2 (b0 h) (f h).2⟩
'''
 s=s.replace('end '+ns,more+'\nend '+ns)
 (dst/f'SDIRK8Guarded{nn}PhysicalSquareUnit.lean').write_text(s)
def end(dst):
 s='''module

public import RKCert.ReviewedNative.SDIRK8GuardedOnePhysicalSquareUnit
public import RKCert.ReviewedNative.SDIRK8GuardedTwoPhysicalSquareUnit

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic
open GradedPathHeight ShiftedWords
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- On a genuine nine-edge dependency path, neither end opening of a width-at-most-ten
order-eight method can equal the diagonal or twice the diagonal. This is a statement
about the original tableau over a characteristic-zero field, not a count of reduced roots. -/
theorem no_vertical_end_on_nine_edges (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (walk : ∃j,Steps (edgeMatrix A g) b 9 j) :
    ∀F : Frame A b g,F.t≠g ∧ F.u≠g ∧ F.t≠2*g ∧ F.u≠2*g:=by
  intro F
  obtain ⟨a,b₀⟩:=FibreOne.GuardedInverse.exclude_original o w lo ng hd walk F
  obtain ⟨c,d⟩:=FibreTwo.GuardedInverse.exclude_original o w lo ng hd walk F
  exact ⟨a,b₀,c,d⟩

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic
'''
 (dst/'SDIRK8NineOriginalNoVerticalEnd.lean').write_text(s)
if __name__=='__main__':
 dest=Path(sys.argv[1])
 for n in ('One','Two'):write(n,dest)
 end(dest)
