module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveI3Map
public import RKCert.ReviewedNative.SDIRK8EqualOpeningTensorDegree
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/-! Specialize the first opening and diagonal while retaining the
opposite opening as a polynomial variable. The primitive-cofactor
transport cancels only the paid common guard in the target domain. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open ArchiveQ0 ArchiveQ0.ExteriorPencil.ConstantColumns
open RegularClock RegularClock.KroneckerSource Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

def archiveSectionGuard (g u v : R) : R := g^4*rearGuard u*rearGuard v

noncomputable def archiveSectionCofactors (g u v : R) (i : Fin 4) : R :=
  (polynomialQuotient u v i).eval g

theorem archive_section_factor (g u v : R) (i : Fin 4) :
    archivedRawClockCofactors g u v i=
      archiveSectionGuard g u v*archiveSectionCofactors g u v i := by
  simpa only [archiveSectionGuard,archiveSectionCofactors,RingHom.id_apply,eval₂_id] using
    archive_eval_cofactor_factor (RingHom.id R) g u v i

private theorem rear_guard_map (f : R→+*S) (u : R) :
    f (rearGuard u)=rearGuard (f u) := by
  simp [rearGuard,map_ofNat]

private theorem section_guard_map (f : R→+*S) (g u v : R) :
    f (archiveSectionGuard g u v)=archiveSectionGuard (f g) (f u) (f v) := by
  simp [archiveSectionGuard,rear_guard_map]

theorem archive_section_cofactors_map [IsDomain S] (f : R→+*S) (g u v : R)
    (live : archiveSectionGuard (f g) (f u) (f v)≠0) (i : Fin 4) :
    f (archiveSectionCofactors g u v i)=archiveSectionCofactors (f g) (f u) (f v) i := by
  have h := congrArg f (archive_section_factor g u v i)
  rw [archive_raw_cofactor_map,archive_section_factor (f g) (f u) (f v),
    map_mul,section_guard_map] at h
  exact mul_left_cancel₀ live h.symm

/-- The symmetric clock equation, as a polynomial in the
opposite opening, with diagonal and first opening in the base. -/
noncomputable def archiveOppositeS (g u : R) : R[X] :=
  tensorValue (C g) (C u+X) (C u*X) SymmetricSource.coefficients

/-- The omitted-row equation with the same opposite variable.
Its normalized cofactors use coefficient shifts, not inverses. -/
noncomputable def archiveOppositeI3 (g u : R) : R[X] :=
  archivePrimitiveI3 (C g) (C u) X (archiveSectionCofactors (C g) (C u) X)

theorem archive_opposite_S_map (f : R→+*S) (g u : R) :
    (archiveOppositeS g u).map f=archiveOppositeS (f g) (f u) := by
  let F:=mapRingHom f
  have eg : F (C g)=C (f g) := by simp [F]
  have eu : F (C u)=C (f u) := by simp [F]
  have ex : F (X:R[X])=(X:S[X]) := by simp [F]
  have h := FrontClock.map_tensor F (C g) (C u+X) (C u*X) SymmetricSource.coefficients
  rw [map_add,map_mul,eg,eu,ex] at h
  exact h

private theorem guard_opposite_live [IsDomain S] (g u : S) (hg : g≠0) (hu : rearGuard u≠0) :
    archiveSectionGuard (C g) (C u) (X:S[X])≠0 := by
  have h1 : (X:S[X])-1≠0 := by
    simpa only [C_1] using X_sub_C_ne_zero (1:S)
  have h2 : (X:S[X])-2≠0 := by
    simpa only [C_ofNat] using X_sub_C_ne_zero (2:S)
  have hh : rearGuard (C u)≠0 := by
    rw [←rear_guard_map (C : S→+*S[X]) u]
    exact C_ne_zero.mpr hu
  have hhX : rearGuard (X:S[X])≠0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ h1)) h2
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (C_ne_zero.mpr hg)) hh) hhX

theorem archive_opposite_I3_map [IsDomain S] (f : R→+*S) (g u : R)
    (hg : f g≠0) (hu : rearGuard (f u)≠0) :
    (archiveOppositeI3 g u).map f=archiveOppositeI3 (f g) (f u) := by
  let F:=mapRingHom f
  have eg : F (C g)=C (f g) := by simp [F]
  have eu : F (C u)=C (f u) := by simp [F]
  have ev : F (X:R[X])=(X:S[X]) := by simp [F]
  have live : archiveSectionGuard (F (C g)) (F (C u)) (F X)≠0 := by
    rw [eg,eu,ev]
    exact guard_opposite_live (f g) (f u) hg hu
  have qc := funext (archive_section_cofactors_map F (C g) (C u) X live)
  have h:=archivePrimitiveI3_map F (C g) (C u) X (archiveSectionCofactors (C g) (C u) X)
  rw [qc,eg,eu,ev] at h
  exact h

local instance : Fact (Nat.Prime 1031) := ⟨by norm_num⟩

/-- Evaluate g at 1 and send the first opening to 559, without
specializing the remaining opposite-opening indeterminate. -/
theorem archive_opposite_section_1031 (f : R→+*ZMod 1031) (u : R) (hu : f u=559) :
    (archiveOppositeS (X:R[X]) (C u)).map (eval₂RingHom f 1)=
      archiveOppositeS (1:ZMod 1031) 559 ∧
    (archiveOppositeI3 (X:R[X]) (C u)).map (eval₂RingHom f 1)=
      archiveOppositeI3 (1:ZMod 1031) 559 := by
  let s:=eval₂RingHom f (1:ZMod 1031)
  have eg : s (X:R[X])=1 := by simp [s]
  have eu : s (C u)=559 := by simp [s,hu]
  have hg : s (X:R[X])≠0 := by rw [eg]; exact one_ne_zero
  have hv : rearGuard (s (C u))≠0 := by rw [eu]; decide
  constructor
  · rw [archive_opposite_S_map,eg,eu]
  · rw [archive_opposite_I3_map s (X:R[X]) (C u) hg hv,eg,eu]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
