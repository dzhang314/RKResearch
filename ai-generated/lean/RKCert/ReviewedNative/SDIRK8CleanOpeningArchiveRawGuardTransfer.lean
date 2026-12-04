module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveRowScaling
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Use the raw cofactors and polynomial forward coefficients after
clearing the common guard. The raw row is defined over rings;
the comparison with the earlier normalized row is over a field. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open SmallProjectiveCubicCut RegularClock CubicReads DelayedRatio

section Ring
variable {R : Type*} [CommRing R]

def archiveCleanForwardNumerator (u : R) : Fin 3→R := ![1+u,u-4,5-2*u]

def archiveCleanPolynomialRow (g u v : R) (i : Fin 4) : Fin 3→R :=
  let q:=archivedRawClockCofactors g u v
  archiveParameterRow g v (archiveCleanForwardNumerator u) (2+4*u)
    (archiveCofactorDeck g u v q) (archiveCofactorFifth g u v q) i

def archiveCleanPolynomialMinor (g u v : R) (i : Fin 4) : R :=
  incidenceDet (fun j=>archiveCleanPolynomialRow g u v (i.succAbove j))

end Ring

variable {K : Type*} [Field K] [CharZero K]

theorem archive_clean_forward_polynomial (u : K) (clean : beta u=0) :
    (fun j=>2*forwardCoefficients u j)=archiveCleanForwardNumerator u ∧
    2*archiveForwardEpsilon (forwardCoefficients u)=2+4*u := by
  have Q : u^2=1+2*u := by
    unfold beta at clean
    linear_combination -clean
  have live : u≠0 := by
    intro zero
    rw [zero] at Q
    norm_num at Q
  have den : (2:K)*u^2≠0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 live)
  have quotient (n c : K) (read : n=c*u^2) : 2*(n/(2*u^2))=c := by
    rw [←mul_div_assoc]
    apply (div_eq_iff den).mpr
    rw [read]
    ring
  have e0 : (1+u)*(1+2*u)=(1+u)*u^2 := by rw [Q]
  have e1 : -2-3*u=(u-4)*u^2 := by linear_combination -(u-2)*Q
  have e2 : 1=(5-2*u)*u^2 := by linear_combination (2*u-1)*Q
  have a (j : Fin 3) : 2*forwardCoefficients u j=archiveCleanForwardNumerator u j := by
    fin_cases j
    · exact quotient _ _ e0
    · exact quotient _ _ e1
    · exact quotient _ _ e2
  refine ⟨funext a,?_⟩
  have last:=a (2:Fin 3)
  change 2*forwardCoefficients u 2=5-2*u at last
  unfold archiveForwardEpsilon
  linear_combination -(2:K)*last

theorem archive_clean_polynomial_minor_scale (g u v : K) (guard : ratioGuard g u v≠0)
    (clean : beta u=0) (i : Fin 4) :
    archiveCleanPolynomialMinor g u v i=
      (8:K)*(ratioGuard g u v)^(archiveMinorGuardPower i)*archiveParameterMinor g u v (i.succAbove) := by
  let h:=ratioGuard g u v
  let q:=archivePrimitiveCofactors g u v
  let p:=archiveCofactorDeck g u v q
  let rho:=archiveCofactorFifth g u v q
  let a:=forwardCoefficients u
  let ε:=archiveForwardEpsilon a
  have cofactors : archivedRawClockCofactors g u v=fun k=>h*q k := by
    funext k
    change archivedRawClockCofactors g u v k=h*(h⁻¹*archivedRawClockCofactors g u v k)
    rw [←mul_assoc,mul_inv_cancel₀ (show h≠0 from guard),one_mul]
  obtain ⟨coef,eps⟩:=archive_clean_forward_polynomial u clean
  let row:=fun j=>archiveParameterRow g v a ε (archiveRescaleDeck h p) (archiveScalePair h rho) j
  have rows (j : Fin 4) : archiveCleanPolynomialRow g u v j=fun k=>2*row j k := by
    change archiveParameterRow g v (archiveCleanForwardNumerator u) (2+4*u)
      (archiveCofactorDeck g u v (archivedRawClockCofactors g u v))
      (archiveCofactorFifth g u v (archivedRawClockCofactors g u v)) j=_
    rw [cofactors,archive_cofactor_deck_scale,archive_cofactor_fifth_scale,←coef,←eps]
    exact archive_parameter_forward_scale g v 2 a ε (archiveRescaleDeck h p)
      (archiveScalePair h rho) j
  have rs : (fun j=>archiveCleanPolynomialRow g u v (i.succAbove j))=
      (fun j k=>(2:K)*row (i.succAbove j) k) := funext (fun j=>rows (i.succAbove j))
  calc
    _=(8:K)*incidenceDet (fun j=>row (i.succAbove j)):=by
      unfold archiveCleanPolynomialMinor
      rw [rs,incidenceDet_row_scale]
      ring
    _=_:=by
      change (8:K)*incidenceDet (fun j=>archiveParameterRow g v a ε (archiveRescaleDeck h p)
        (archiveScalePair h rho) (i.succAbove j))=_
      rw [archive_parameter_guard_minor]
      change (8:K)*(h^(archiveMinorGuardPower i)*archiveParameterMinor g u v (i.succAbove))=
        (8:K)*h^(archiveMinorGuardPower i)*archiveParameterMinor g u v (i.succAbove)
      ring

variable {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- The raw, division-free functions vanish on the original clean
source chart under exactly the previously stated profile hypotheses. -/
theorem actual_archive_clean_polynomial_minors (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) (sourceOnly : ∀i, i≠F.spine.node 0 → D2 A i=0)
    (opposite : beta (F.u/g)≠0) (i : Fin 4) :
    archiveCleanPolynomialMinor g (F.t/g) (F.u/g) i=0 := by
  obtain ⟨guard,zero⟩:=actual_archive_parameter_minors F o lo ng hd clean sourceOnly opposite
  rw [archive_clean_polynomial_minor_scale _ _ _ guard clean,zero (i.succAbove),mul_zero]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
