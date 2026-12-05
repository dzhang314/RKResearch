module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveLeadingClock
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveLeadingLHData
public import RKCert.ReviewedNative.IntegerHornerCoefficientMod

@[expose] public section

/-! Match the antidiagonal read directly from the original
integer tensor. The check selects only row j, column 18-j;
no expanded bivariate polynomial or guessed degree is used. -/
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock
open IntegerPolyRootReplay

/-- Gather the exact diagonal coefficient list of the prescribed
opposite-variable coefficient. All original integer entries are
read from the source tensor, not from a duplicated table. -/
def tensorOppositeCoeffs (u : ℤ) : ℕ→List (List ZP)→ZP
  | _, []=>[]
  | 0, p::_=>p.getD 0 []
  | d+1, p::t=>IntegerPolyRootReplay.add (p.getD (d+1) [])
      (scale u (tensorOppositeCoeffs u d t))

variable {R : Type*} [CommRing R]

theorem tensor_opposite_coeffs_eval (g : R) (u : ℤ) (d : ℕ) (t : List (List ZP)) :
    eval (tensorOppositeCoeffs u d t) g=tensorOppositeTop g (u:R) d t := by
  induction t generalizing d with
  | nil=>cases d <;> rfl
  | cons p t ih =>
    cases d with
    | zero=>rfl
    | succ d=>
      simp only [tensorOppositeCoeffs,tensorOppositeTop,eval_add,eval_scale,ih]

end RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock

namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LeadingLHSection
open IntegerPolyRootReplay RegularClock
open RKResearch.Certified.PolynomialCapRead

/-- Forty-three modular coefficients, recovered by exact
integer accumulation from the original symmetric tensor. -/
theorem leading_clock_coeffs_check :
    (FrontClock.tensorOppositeCoeffs 559 18 SymmetricSource.coefficients).map
      (fun a=>a%1031)=lBlocks.flatten := by decide

variable {R : Type*} [CommRing R]

/-- The prescribed residue of the actual clock read is this
same short Horner list in every commutative ring of characteristic
1031 (more generally, whenever 1031 maps to zero). -/
theorem leading_clock_eq_receipt (g : R) (hp : (1031:R)=0) :
    leadingArchiveClock g 559=eval lBlocks.flatten g := by
  have h:=FrontClock.tensor_opposite_coeffs_eval (R:=R) g 559 18 SymmetricSource.coefficients
  have hpI : ((1031:ℤ):R)=0 := by simpa only [Int.cast_ofNat] using hp
  have hmod:=eval_map_emod g 1031 hpI
    (FrontClock.tensorOppositeCoeffs 559 18 SymmetricSource.coefficients)
  rw [leading_clock_coeffs_check] at hmod
  simpa only [leadingArchiveClock,Int.cast_ofNat] using h.symm.trans hmod.symm

theorem archive_opposite_S_top_1031 (g : R) (hp : (1031:R)=0) :
    AtCap (archiveOppositeS g 559) 18 (eval lBlocks.flatten g) := by
  rw [←leading_clock_eq_receipt g hp]
  exact archive_opposite_S_top g 559

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LeadingLHSection
