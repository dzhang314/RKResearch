module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveOriginal

@[expose] public section

/-! Once the six homogeneous pairs have been fitted, the archived
word uses only those pairs. Its ring-level entries need no Frame.
The specialization of the scalar parameters retains all assumptions
of the original tableau endpoint. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open SmallProjectiveCubicCut RegularClock ShiftedWords CubicReads DelayedRatio

def archivePairWord {R : Type*} (pairs : Fin 6→Pair R) (i : Fin 4) : List (Option (Pair R)) :=
  ((List.finRange 5).filter (fun j=>decide (j.val≠i.val))).map
    (fun j=>some (pairs ⟨j.val,by have h:=j.isLt;omega⟩))

section Ring
variable {R : Type*} [CommRing R]

def archiveParameterE (g v : R) (pairs : Fin 6→Pair R) (i : Fin 4) :=
  g*(pairs (archiveOpeningIndex i)).z*
    signedArchiveFlow g v (some (pairs 5)::archivePairWord pairs i) 0

def archiveParameterO (g v : R) (pairs : Fin 6→Pair R) (i : Fin 4) :=
  let p:=pairs (archiveOpeningIndex i)
  let q:=pairs 5
  (p.x*q.z-p.z*q.x)*signedArchiveFlow g v (archivePairWord pairs i++[none]) 0

/-- A ring-level incidence row with both forward coefficients and
the constant epsilon supplied explicitly. No division is performed
at this level. -/
def archiveParameterRow (g v : R) (a : Fin 3→R) (ε : R)
    (pairs : Fin 6→Pair R) (rho : Pair R) (i : Fin 4) : Fin 3→R :=
  let p:=pairs (archiveOpeningIndex i)
  let q:=g*p.z
  let y:=p.z-p.x
  let e:=archiveParameterE g v pairs i
  let f:=archiveParameterO g v pairs i
  let be:=archivedBE v q y e f
  let ze:=archivedZE v q y e f
  let P:=if i=3 then archiveFifthNumerator a p.x q (pairs 2).x (g*(pairs 2).z) rho.x rho.z
    else archiveForwardP a p.x q
  let W:=if i=3 then ε*(g*(pairs 2).z)*rho.x else ε
  ![P*be,W*q*ze,W*y*ze]

end Ring

variable {K : Type*} [Field K]

def pureArchiveRow (g u v : K) (i : Fin 4) : Fin 3→K :=
  archiveParameterRow g v (forwardCoefficients u) (archiveForwardEpsilon (forwardCoefficients u))
    (archiveClockDeck g u v) (archiveFifthPair g u v) i

def archiveParameterMinor (g u v : K) (pick : Fin 3→Fin 4) : K :=
  incidenceDet (fun r j=>pureArchiveRow g u v (pick r) j)

variable {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem archive_parameter_interior_word (F : Frame A b g) (pairs : Fin 6→Pair K) (i : Fin 4) :
    (archivedInteriorMarks F pairs i).map (fun p=>some p.2)=archivePairWord pairs i := by
  rw [archivedInteriorMarks,archivePairWord,List.map_map]
  rfl

theorem archive_parameter_nodal_E (F : Frame A b g) (pairs : Fin 6→Pair K) (i : Fin 4) :
    archivedNodalE F pairs i=archiveParameterE g (F.u/g) pairs i := by
  unfold archivedNodalE archiveParameterE
  simp only [archivedSixMarks,List.map_cons,archive_parameter_interior_word]
  rfl

theorem archive_parameter_nodal_O (F : Frame A b g) (pairs : Fin 6→Pair K) (i : Fin 4) :
    archivedNodalO F pairs i=archiveParameterO g (F.u/g) pairs i := by
  unfold archivedNodalO archiveParameterO
  rw [archive_parameter_interior_word F pairs i]
  rfl

theorem archive_parameter_row_matches (F : Frame A b g) (pairs : Fin 6→Pair K)
    (rho : Pair K) (i : Fin 4) :
    archivedIncidenceRow F pairs rho i=
      archiveParameterRow g (F.u/g) (forwardCoefficients (F.t/g))
        (archiveForwardEpsilon (forwardCoefficients (F.t/g))) pairs rho i := by
  simp only [archivedIncidenceRow,archiveParameterRow,archive_parameter_nodal_E,
    archive_parameter_nodal_O,archivedTapNumerator,archivedTapMultiplier]

variable [CharZero K]

/-- The presented minors are now functions of the diagonal and
the two opening ratios only. Their vanishing retains the explicit
clean/source-only/opposite hypotheses, and the ratio guard is paid
by the original frame. -/
theorem actual_archive_parameter_minors (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) (sourceOnly : ∀i, i≠F.spine.node 0 → D2 A i=0)
    (opposite : beta (F.u/g)≠0) :
    ratioGuard g (F.t/g) (F.u/g)≠0 ∧
      ∀pick : Fin 3→Fin 4,archiveParameterMinor g (F.t/g) (F.u/g) pick=0 := by
  obtain ⟨guard,zero⟩:=actual_clock_archived_four_minors F o lo ng hd clean sourceOnly opposite
  refine ⟨guard,?_⟩
  intro pick
  let u:=F.t/g
  let v:=F.u/g
  have same : (fun r=>archivedIncidenceRow F (archiveClockDeck g u v)
      (archiveFifthPair g u v) (pick r))=(fun r=>pureArchiveRow g u v (pick r)) :=
    funext (fun r=>archive_parameter_row_matches F (archiveClockDeck g u v)
      (archiveFifthPair g u v) (pick r))
  change incidenceDet (fun r=>pureArchiveRow g u v (pick r))=0
  rw [←same]
  exact zero pick

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
