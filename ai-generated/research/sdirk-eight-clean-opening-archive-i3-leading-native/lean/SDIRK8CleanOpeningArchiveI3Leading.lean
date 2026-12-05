module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveRowLeading
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveI3Map

@[expose] public section

/-! Read the actual raw omitted-fourth incidence at the sum
of its three row caps. Naturality follows from the old
supplied-cofactor incidence map, without copying any leading
word, clock, or bracket formulas. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open Polynomial SmallProjectiveCubicCut
open ArchiveQ0.ExteriorPencil.ConstantColumns
open RKResearch.Certified.PolynomialCapRead

variable {R S : Type*} [CommRing R] [CommRing S]

theorem incidence_det_read {M : Fin 3→Fin 3→R[X]} {N : Fin 3→Fin 3→R}
    (d : Fin 3→ℕ) (h : ∀ i j,AtCap (M i j) (d i) (N i j)) :
    AtCap (incidenceDet M) (d 0+(d 1+d 2)) (incidenceDet N) :=
  add
    (sub
      (mul (h 0 0) (sub (mul (h 1 1) (h 2 2)) (mul (h 1 2) (h 2 1))))
      (mul (h 0 1) (sub (mul (h 1 0) (h 2 2)) (mul (h 1 2) (h 2 0)))))
    (mul (h 0 2) (sub (mul (h 1 0) (h 2 1)) (mul (h 1 1) (h 2 0))))

/-- Supply the actual raw fourth cofactors, without a ratio guard. -/
def archiveRawI3 (g u v : R) : R :=
  archivePrimitiveI3 g u v (archivedRawClockCofactors g u v)

/-- Omitting index 3 leaves precisely the ordinary three rows.
The fifth clock pair is never read, even if it vanishes. -/
theorem archive_clean_polynomial_minor_last_eq_rawI3 (g u v : R) :
    archiveCleanPolynomialMinor g u v 3=archiveRawI3 g u v := by
  unfold archiveCleanPolynomialMinor archiveRawI3 archivePrimitiveI3
  rw [show (3:Fin 4)=Fin.last 3 from rfl,Fin.succAbove_last]
  apply congrArg incidenceDet
  funext i j
  unfold archiveCleanPolynomialRow archiveParameterRow
  have no : i.castSucc≠(3:Fin 4) := Fin.castSucc_ne_last i
  simp only [ite_eq_right no]

theorem archive_raw_I3_map (f : R→+*S) (g u v : R) :
    f (archiveRawI3 g u v)=archiveRawI3 (f g) (f u) (f v) := by
  simp only [archiveRawI3,archivePrimitiveI3_map,archive_raw_cofactor_map]

noncomputable def archiveRawOppositeI3 (g u : R) : R[X] :=
  archiveRawI3 (C g) (C u) X

def leadingArchiveRawI3 (g u : R) : R :=
  incidenceDet (leadingArchiveRawOrdinaryRow g u)

theorem archive_raw_opposite_I3_top (g u : R) :
    AtCap (archiveRawOppositeI3 g u) 348 (leadingArchiveRawI3 g u) := by
  unfold archiveRawOppositeI3
  rw [←archive_clean_polynomial_minor_last_eq_rawI3]
  unfold archiveCleanPolynomialMinor
  rw [show (3:Fin 4)=Fin.last 3 from rfl,Fin.succAbove_last]
  exact incidence_det_read archiveOrdinaryRowCap (archive_raw_ordinary_row_top g u)

theorem archive_raw_opposite_I3_map (f : R→+*S) (g u : R) :
    (archiveRawOppositeI3 g u).map f=archiveRawOppositeI3 (f g) (f u) := by
  let F:=mapRingHom f
  have eg : F (C g)=C (f g) := by simp [F]
  have eu : F (C u)=C (f u) := by simp [F]
  have ex : F (X:R[X])=(X:S[X]) := by simp [F]
  have h:=archive_raw_I3_map F (C g) (C u) X
  rw [eg,eu,ex] at h
  exact h

/-- Coefficient maps on the actual raw polynomial automatically
transport the prescribed coefficient read. -/
theorem leading_archive_raw_I3_map (f : R→+*S) (g u : R) :
    f (leadingArchiveRawI3 g u)=leadingArchiveRawI3 (f g) (f u) := by
  calc
    _=f ((archiveRawOppositeI3 g u).coeff 348) :=
      congrArg f (archive_raw_opposite_I3_top g u).2.symm
    _=((archiveRawOppositeI3 g u).map f).coeff 348 := by rw [coeff_map]
    _=(archiveRawOppositeI3 (f g) (f u)).coeff 348 := by rw [archive_raw_opposite_I3_map]
    _=_ := (archive_raw_opposite_I3_top (f g) (f u)).2

theorem leading_archive_raw_I3_eval (g u : R) :
    (leadingArchiveRawI3 (X:R[X]) (C u)).eval g=leadingArchiveRawI3 g u := by
  simpa only [coe_evalRingHom,eval_X,eval_C] using
    leading_archive_raw_I3_map (evalRingHom g) (X:R[X]) (C u)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
