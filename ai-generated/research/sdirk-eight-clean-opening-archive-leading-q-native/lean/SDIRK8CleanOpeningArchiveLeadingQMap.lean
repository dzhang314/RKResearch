module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveRawLeading
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveEvaluation

@[expose] public section

/-! Naturality of the prescribed cofactor read follows from
the already checked raw cofactor map and coefficient-at-cap
identity. No separate leading cell map is introduced. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open Polynomial ArchiveQ0.ExteriorPencil.ConstantColumns

variable {R S : Type*} [CommRing R] [CommRing S]

theorem leading_archive_raw_Q_map (f : R→+*S) (g u : R) (i : Fin 4) :
    f (leadingArchivedRawClockCofactors g u i)=
      leadingArchivedRawClockCofactors (f g) (f u) i := by
  let F:=mapRingHom f
  have eg : F (C g)=C (f g) := by simp [F]
  have eu : F (C u)=C (f u) := by simp [F]
  have ex : F (X:R[X])=(X:S[X]) := by simp [F]
  have eq:=archive_raw_cofactor_map F (C g) (C u) X i
  rw [eg,eu,ex] at eq
  calc
    _=f ((archivedRawClockCofactors (C g) (C u) X i).coeff 18) :=
      congrArg f (archive_raw_cofactors_top g u i).2.symm
    _=((archivedRawClockCofactors (C g) (C u) X i).map f).coeff 18 := by rw [coeff_map]
    _=(archivedRawClockCofactors (C (f g)) (C (f u)) X i).coeff 18 :=
      congrArg (fun p : S[X]=>p.coeff 18) eq
    _=_ := (archive_raw_cofactors_top (f g) (f u) i).2

theorem leading_archive_raw_Q_eval (g u : R) (i : Fin 4) :
    (leadingArchivedRawClockCofactors (X:R[X]) (C u) i).eval g=
      leadingArchivedRawClockCofactors g u i := by
  simpa only [coe_evalRingHom,eval_X,eval_C] using
    leading_archive_raw_Q_map (evalRingHom g) (X:R[X]) (C u) i

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
