module

public import RKCert.ReviewedNative.ValuationChosenResidueIngress
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveSqrt2Physical
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/-! Select the residue orientation of the actual first opening
in the original field. No assumption that the diagonal, opposite
opening or ambient field is integral or algebraic is introduced. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Sqrt2Section
open Polynomial
open SmallProjectiveCubicCut RegularClock CubicReads DelayedRatio

local instance : Fact (Nat.Prime 1031) := ⟨by norm_num⟩

theorem residue_surjective : Function.Surjective residue := by
  intro z
  obtain ⟨n,hn⟩ := ZMod.natCast_zmod_surjective z
  exact ⟨(n:Base),by simpa only [map_natCast] using hn⟩

/-- The chosen place extends the finite section's specified
coefficient residue, not just its residue characteristic. -/
theorem sqrt2_prescribed_place {K : Type*} [Field K]
    (φ : Base→+*K) (inj : Function.Injective φ) :
    ∃ (T : ValuationSubring K) (i : Base→+*T)
      (j : ZMod 1031→+*IsLocalRing.ResidueField T),
      T.subtype.comp i=φ ∧ (IsLocalRing.residue T).comp i=j.comp residue ∧
      CharP (IsLocalRing.ResidueField T) 1031 ∧
      IsLocalRing.residue T (i firstOpening)=(559:IsLocalRing.ResidueField T) := by
  obtain ⟨T,i,j,inside,reduce⟩ :=
    RKResearch.Certified.ValuationChosenResidue.exists_domination φ inj residue residue_surjective
  have char : CharP (IsLocalRing.ResidueField T) 1031 := by
    apply (CharP.charP_iff_prime_eq_zero (by norm_num : Nat.Prime 1031)).2
    have h : ((1031:Nat):ZMod 1031)=0 := by decide
    simpa only [map_natCast,map_zero] using congrArg j h
  refine ⟨T,i,j,inside,reduce,char,?_⟩
  change ((IsLocalRing.residue T).comp i) firstOpening=_
  rw [reduce,RingHom.comp_apply,residue_firstOpening,map_ofNat]

variable {K : Type*} [Field K] [CharZero K]
variable {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- The original clean-opening frame supplies an oriented place and
the already proved nonzero eliminant root there. This is not yet
a claim that the original diagonal or its reciprocal lies in T. -/
theorem actual_archive_oriented_place (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) (sourceOnly : ∀i, i≠F.spine.node 0 → D2 A i=0)
    (opposite : beta (F.u/g)≠0) :
    ∃ (T : ValuationSubring K) (i : Base→+*T)
      (j : ZMod 1031→+*IsLocalRing.ResidueField T),
      CharP (IsLocalRing.ResidueField T) 1031 ∧
      Function.Injective (T.subtype.comp i) ∧
      (T.subtype.comp i) firstOpening=F.t/g ∧
      (IsLocalRing.residue T).comp i=j.comp residue ∧
      IsLocalRing.residue T (i firstOpening)=(559:IsLocalRing.ResidueField T) ∧
      diagonalEliminant.map (T.subtype.comp i)≠0 ∧
      (diagonalEliminant.map (T.subtype.comp i)).eval g=0 := by
  obtain ⟨φ,inj,op,live,zero⟩ :=
    actual_archive_nonzero_eliminant_root F o lo ng hd clean sourceOnly opposite
  obtain ⟨T,i,j,inside,reduce,char,res⟩ := sqrt2_prescribed_place φ inj
  exact ⟨T,i,j,char,by simpa only [inside] using inj,
    by simpa only [inside] using op,reduce,res,
    by simpa only [inside] using live,by simpa only [inside] using zero⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Sqrt2Section
