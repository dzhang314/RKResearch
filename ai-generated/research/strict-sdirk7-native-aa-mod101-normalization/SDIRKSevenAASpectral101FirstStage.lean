module
public import SDIRKSevenAASpectral101Normalize
public import SDIRKSevenScaledMonicRoot


@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open Polynomial Module
open RKResearch.FiniteFreeResidueLift

noncomputable section
set_option linter.style.haveILetI false

local instance : Fact (1<(101:Nat)) := ⟨by decide⟩

theorem mod101_unit_of_ne_zero {l : Mod101} (h : l≠0) : IsUnit l := by
  obtain ⟨k,rfl⟩ := ZMod.natCast_zmod_surjective l
  apply (ZMod.isUnit_iff_coprime k 101).mpr
  apply Nat.Coprime.symm
  apply (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 101)).mpr
  rwa [←CharP.cast_eq_zero_iff Mod101]

def spectral101Lead : ℤ := aaJointQuotient.coeff 1757

/-- The nonzero normalized scale is the reduction of the literal top
integer coefficient, rather than a new field guard on the method. -/
structure Spectral101Scale : Prop where
  nz : ZTo101 spectral101Lead≠0
  normalized : bar101 aaJointQuotient=C (ZTo101 spectral101Lead)*spectral101Polynomial

theorem spectral101Scale_of_replays (strip : aaJointStrip∣aaJointResultant)
    (r0 : res101Passed0=true) (r1 : res101Passed1=true) (r2 : res101WidePassed=true)
    (s : spectral101SamplePassed=true) : Spectral101Scale := by
  obtain ⟨l,ln,eq⟩ := aa_stripped_mod101_normalized_of_replays strip r0 r1 r2 s
  have e := congrArg (fun p : Mod101[X]=>p.coeff 1757) eq
  have h : spectral101Polynomial.coeff 1757=1 := by
    rw [←spectral101Polynomial_degree,coeff_natDegree,spectral101Polynomial_monic.leadingCoeff]
  change (bar101 aaJointQuotient).coeff 1757=(C l*spectral101Polynomial).coeff 1757 at e
  rw [coeff_map,coeff_C_mul,h,mul_one] at e
  change ZTo101 spectral101Lead=l at e
  refine ⟨fun w=>ln (e.symm.trans w), ?_⟩
  rw [e]
  exact eq

abbrev spectral101IntegralPoly : ℤ[X] := scaledMonicRoot aaJointQuotient 1757
abbrev Spectral101Integral := MonicQuotient.Q spectral101IntegralPoly
abbrev Spectral101Residue := MonicQuotient.Q spectral101Polynomial
abbrev finiteSpectralSum : Spectral101Residue := MonicQuotient.root spectral101Polynomial
abbrev integralSpectralRoot : Spectral101Integral := MonicQuotient.root spectral101IntegralPoly

/-- Reduction maps Y=L S to the unscaled spectral residue model. -/
def spectral101Red (receipt : Spectral101Scale) : Spectral101Integral→+*Spectral101Residue :=
  MonicQuotient.ev spectral101IntegralPoly ((algebraMap Mod101 Spectral101Residue).comp ZTo101)
    (algebraMap Mod101 Spectral101Residue (ZTo101 spectral101Lead)*finiteSpectralSum)
    (scaledRoot_over_residue ZTo101 aaJointQuotient spectral101Polynomial 1757 (by decide)
      aaJointQuotient_degree_le receipt.normalized)

variable {K : Type*} [Field K] [CharZero K]

theorem spectral101_exact_root (s : K) (h : aaJointQuotient.eval₂ (Int.castRingHom K) s=0) :
    spectral101IntegralPoly.eval₂ (Int.castRingHom K) ((spectral101Lead:K)*s)=0 := by
  show (scaledMonicRoot aaJointQuotient 1757).eval₂ (Int.castRingHom K)
    ((Int.castRingHom K) (aaJointQuotient.coeff 1757)*s)=0
  rw [scaledMonicRoot_eval aaJointQuotient 1757 (by decide) aaJointQuotient_degree_le,h,mul_zero]

def spectral101Ev (s : K) (h : aaJointQuotient.eval₂ (Int.castRingHom K) s=0) : Spectral101Integral→+*K :=
  MonicQuotient.ev spectral101IntegralPoly (Int.castRingHom K) ((spectral101Lead:K)*s) (spectral101_exact_root s h)

/-- The whole mod-101 monic degree-1757 model can be used directly as
the residue in any further tower; no good reduction of s is assumed. -/
theorem spectral101_unit_detect (r : Spectral101Scale) (s : K)
    (h : aaJointQuotient.eval₂ (Int.castRingHom K) s=0) (a : Spectral101Integral)
    (u : IsUnit (spectral101Red r a)) : spectral101Ev s h a≠0 := by
  let b := MonicQuotient.basis (scaledMonicRoot_monic aaJointQuotient 1757) (scaledMonicRoot_degree aaJointQuotient 1757)
  let c := (MonicQuotient.basis spectral101Polynomial_monic spectral101Polynomial_degree).isUnitSMul
    (w:=fun i : Fin 1757=>(ZTo101 spectral101Lead)^i.val) (fun i=>(mod101_unit_of_ne_zero r.nz).pow i.val)
  have co : Compatible ZTo101 (spectral101Red r) b c :=
    scaledBasis_compatible ZTo101 aaJointQuotient spectral101Polynomial 1757 (by decide)
      aaJointQuotient_degree_le spectral101Polynomial_monic spectral101Polynomial_degree (mod101_unit_of_ne_zero r.nz) r.normalized
  exact nonzero_of_residue_unit ZTo101 (spectral101Red r) (Int.castRingHom K) (spectral101Ev s h)
    b c ZMod.intCast_surjective co (fun a=>MonicQuotient.ev_algebraMap _ _ _ _ a) Int.cast_injective a u

theorem spectral101_sum_link (r : Spectral101Scale) (s : K)
    (h : aaJointQuotient.eval₂ (Int.castRingHom K) s=0) :
    JointFraction (spectral101Ev s h) (spectral101Red r) s finiteSpectralSum := by
  let a : Spectral101Integral := algebraMap ℤ Spectral101Integral spectral101Lead
  have ea : spectral101Ev s h a=(spectral101Lead:K) := MonicQuotient.ev_algebraMap _ _ _ _ _
  have ra : spectral101Red r a=algebraMap Mod101 Spectral101Residue (ZTo101 spectral101Lead) :=
    MonicQuotient.ev_algebraMap _ _ _ _ _
  have nb : IsUnit (spectral101Red r a) := by
    rw [ra]
    exact (mod101_unit_of_ne_zero r.nz).map (algebraMap Mod101 Spectral101Residue)
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp nb
  have an := spectral101_unit_detect r s h a nb
  have ja := JointFraction.point (spectral101Ev s h) (spectral101Red r) a
  have jy := JointFraction.point (spectral101Ev s h) (spectral101Red r) integralSpectralRoot
  have ji := JointFraction.invOf (spectral101Ev s h) (spectral101Red r) ja
    (spectral101_unit_detect r s h) hv
  have j := JointFraction.mul (spectral101Ev s h) (spectral101Red r) jy ji
  have ey : spectral101Ev s h integralSpectralRoot=(spectral101Lead:K)*s := MonicQuotient.ev_root _ _ _ _
  have ry : spectral101Red r integralSpectralRoot=(spectral101Red r a)*finiteSpectralSum := by
    rw [ra]
    exact MonicQuotient.ev_root _ _ _ _
  have nl : (spectral101Lead:K)≠0 := by rw [←ea]; exact an
  rw [ey,ea,ry,mul_right_comm _ finiteSpectralSum v,hv,one_mul,
    mul_right_comm _ s _,mul_inv_cancel₀ nl,one_mul] at j
  exact j

#print axioms spectral101Scale_of_replays
#print axioms spectral101_unit_detect
#print axioms spectral101_sum_link

end
end RKResearch.Certified.MixedResidue.AAFour
end
