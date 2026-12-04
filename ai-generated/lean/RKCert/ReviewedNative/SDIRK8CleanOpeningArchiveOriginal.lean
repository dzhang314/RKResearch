module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveIncidence
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveMiddle
public import RKCert.ReviewedNative.SDIRK8NineCompleteLostClocks
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! All six archived clock pairs and the original fifth pair
fit the actual tableau without a cofactor or middle inversion.
The four incidence minors are consequently necessary on the
explicitly stated clean-source chart. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open SmallProjectiveCubicCut RegularClock ShiftedWords GradedPathHeight CubicReads DelayedRatio

variable {K : Type*} [Field K]

def archiveFifthPair (g u v : K) : Pair K :=
  let q:=archivePrimitiveCofactors g u v
  let t:=archiveClockTable g u v [none]
  ⟨t false true,q 0*t false false⟩

def archiveClockDeck (g u v : K) : Fin 6→Pair K :=
  let q:=archivePrimitiveCofactors g u v
  ![⟨g*(1+u),1⟩,⟨g*(1+2*u),1⟩,⟨q 1,q 0⟩,
    archiveMiddlePair g u v true,archiveMiddlePair g u v false,⟨q 0-q 2,q 0⟩]

variable {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

private theorem archive_frame_walk (F : Frame A b g) : ∃j,Steps (edgeMatrix A g) b 9 j :=
  ⟨F.spine.node 0,F.spine.node 1,F.spine.edge 0,F.spine.node 2,F.spine.edge 1,
    F.spine.node 3,F.spine.edge 2,F.spine.node 4,F.spine.edge 3,
    F.spine.node 5,F.spine.edge 4,F.spine.node 6,F.spine.edge 5,
    F.spine.node 7,F.spine.edge 6,F.spine.node 8,F.spine.edge 7,
    F.spine.node 9,F.spine.edge 8,F.spine.terminal⟩

variable [CharZero K]

theorem actual_archive_fifth_pair (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g) :
    let u:=F.t/g
    let v:=F.u/g
    let rho:=archiveFifthPair g u v
    let r:=((161280:K)/g^6)*archivePrimitiveCofactors g u v 0
    rho.x=r*fifthNumerator F ∧ rho.z=r*fifthDenominator F := by
  let u:=F.t/g
  let v:=F.u/g
  let T:=archiveClockTable g u v [none]
  let q:=archivePrimitiveCofactors g u v
  let k:=(161280:K)/g^6
  have len : ([none] : List (Option K)).length≤1:=by change (1:ℕ)≤1;decide
  have den:=actual_archive_clock_table_entry F o lo ng hd [none] len false false
  have num:=actual_archive_clock_table_entry F o lo ng hd [none] len false true
  change T false false=k*1*1*fifthDenominator F at den
  change T false true=k*1*q 0*fifthNumerator F at num
  simp only [mul_one] at den num
  change T false true=(k*q 0)*fifthNumerator F ∧ q 0*T false false=(k*q 0)*fifthDenominator F
  refine ⟨num,?_⟩
  rw [den]
  ring

theorem actual_archive_clock_deck_fits (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g) :
    let p:=archiveClockDeck g (F.t/g) (F.u/g)
    ∀j,(p j).fits (nodes A (stageDeck F 6 (by decide) j)) := by
  let u:=F.t/g
  have ug : g*u=F.t := by change g*(F.t/g)=F.t;rw [mul_comm,div_mul_cancel₀ _ ng]
  obtain ⟨_,c1,c2,_,_,_⟩:=F.original_six_end_clocks o lo ng hd (F.ends o lo ng hd)
  obtain ⟨c3,c6,_⟩:=actual_archive_primitive_fourths F o lo ng hd
  obtain ⟨c4,c5⟩:=actual_archive_middle_clock_pairs F o lo ng hd
  change nodes A (F.spine.node 1)=g+F.t at c1
  change nodes A (F.spine.node 2)=g+2*F.t at c2
  change ∀ j : Fin 6,(archiveClockDeck g u (F.u/g) j).fits (nodes A (stageDeck F 6 (by decide) j))
  intro j
  fin_cases j
  · change g*(1+u)=1*nodes A (F.spine.node 1)
    rw [one_mul,c1,←ug]
    ring
  · change g*(1+2*u)=1*nodes A (F.spine.node 2)
    rw [one_mul,c2,←ug]
    ring
  · exact c3
  · exact c4
  · exact c5
  · exact c6

/-- An original physical endpoint: the guard is earned from the
nine-edge frame, but the ordinary clean/source-only and opposite
nonclean conditions are still hypotheses. No field specialization or
rank premise enters. -/
theorem actual_clock_archived_four_minors (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) (sourceOnly : ∀i, i≠F.spine.node 0 → D2 A i=0)
    (opposite : beta (F.u/g)≠0) :
    let u:=F.t/g
    let v:=F.u/g
    ratioGuard g u v≠0 ∧ ∀ pick : Fin 3→Fin 4,
      incidenceDet (fun row k=>archivedIncidenceRow F (archiveClockDeck g u v)
        (archiveFifthPair g u v) (pick row) k)=0 := by
  let u:=F.t/g
  let v:=F.u/g
  let pairs:=archiveClockDeck g u v
  let rho:=archiveFifthPair g u v
  let h:=((161280:K)/g^6)*archivePrimitiveCofactors g u v 0
  have fits := actual_archive_clock_deck_fits F o lo ng hd
  obtain ⟨num,den⟩:=actual_archive_fifth_pair F o lo ng hd
  refine ⟨ratioGuard_ne o F.width.le lo ng hd (archive_frame_walk F) F,?_⟩
  intro pick
  exact actual_archive_four_minors F o lo ng hd clean sourceOnly opposite pairs rho h fits num den pick

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
