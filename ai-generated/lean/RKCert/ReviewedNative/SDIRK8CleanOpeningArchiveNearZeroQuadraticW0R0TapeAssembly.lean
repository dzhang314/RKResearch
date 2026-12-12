module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticR0ScaledDet
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C1StrictChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C1MassChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C1ClockChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C2StrictChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C2MassChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C2ClockChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C3StrictChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C3MassChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C3ClockChecked

@[expose] public section

/-! Bind the nine existing signed reads to their three actual
quotient records. No determinant of literal coefficients is
evaluated; this is only the symbolic physical read. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial SmallProjectiveCubicCut
open VerticalHistorical (i38JetMk)
open ArchiveQ0.ExteriorPencil.NormalizedColumns (normalized)
open RKResearch.Certified.PolynomialRankOneConstantColumns (scale)

section
variable {R : Type*} [CommRing R]

def quadraticW0R0Column1 (t z : R) : Segre.Col R :=
  ⟨quadraticTapeRead t z quadraticW0C1StrictTape,
    quadraticTapeRead t z quadraticW0C1MassTape,
    quadraticTapeRead t z quadraticW0C1ClockTape⟩

def quadraticW0R0Column2 (t z : R) : Segre.Col R :=
  ⟨quadraticTapeRead t z quadraticW0C2StrictRemainder,
    quadraticTapeRead t z quadraticW0C2MassRemainder,
    quadraticTapeRead t z quadraticW0C2ClockRemainder⟩

def quadraticW0R0Column3 (t z : R) : Segre.Col R :=
  ⟨quadraticTapeRead t z quadraticW0C3StrictRemainder,
    quadraticTapeRead t z quadraticW0C3MassRemainder,
    quadraticTapeRead t z quadraticW0C3ClockRemainder⟩

def quadraticW0R0TapeDet (t z : R) : R :=
  Segre.det (quadraticW0R0Column1 t z) (quadraticW0R0Column2 t z) (quadraticW0R0Column3 t z)

private theorem w0_col_of_components (p q : Segre.Col R)
    (ha : p.a=q.a) (hb : p.b=q.b) (hc : p.c=q.c) : p=q := by
  cases p with
  | mk pa pb pc =>
    cases q with
    | mk qa qb qc =>
      change pa=qa at ha
      change pb=qb at hb
      change pc=qc at hc
      cases ha
      cases hb
      cases hc
      rfl
end

variable {K : Type*} [Field K] [CharZero K]

theorem actual_quadratic_W0_r0_tape_columns (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let m:=i38JetMk K 32
    let t:=m X
    let z:=m (C (a+b))
    let u:=m (C (1+a))
    let v:=m (quadraticJetCentre b (quadraticLiteralJet a b))
    let d:=m (C (quadraticW0Den:K))
    quadraticW0R0Column1 t z=scale (2*d) (normalized t u v 1) ∧
    quadraticW0R0Column2 t z=scale (2*d^6) (normalized t u v 2) ∧
    quadraticW0R0Column3 t z=scale (2*d^6) (normalized t u v 3) := by
  let m:=i38JetMk K 32
  let t:=m X
  let z:=m (C (a+b))
  let u:=m (C (1+a))
  let v:=m (quadraticJetCentre b (quadraticLiteralJet a b))
  let d:=m (C (quadraticW0Den:K))
  change quadraticW0R0Column1 t z=scale (2*d) (normalized t u v 1) ∧
    quadraticW0R0Column2 t z=scale (2*d^6) (normalized t u v 2) ∧
    quadraticW0R0Column3 t z=scale (2*d^6) (normalized t u v 3)
  refine ⟨?_,?_,?_⟩
  · apply w0_col_of_components
    · exact actual_quadratic_W0_strict_c1_a_checked m a b ha hb
    · exact actual_quadratic_W0_mass_c1_b_checked m a b ha hb
    · exact actual_quadratic_W0_clock_c1_c_checked m a b ha hb
  · apply w0_col_of_components
    · exact actual_quadratic_W0_strict_c2_a_checked a b ha hb
    · exact actual_quadratic_W0_mass_c2_b_checked a b ha hb
    · exact actual_quadratic_W0_clock_c2_c_checked a b ha hb
  · apply w0_col_of_components
    · exact actual_quadratic_W0_strict_c3_a_checked a b ha hb
    · exact actual_quadratic_W0_mass_c3_b_checked a b ha hb
    · exact actual_quadratic_W0_clock_c3_c_checked a b ha hb

theorem actual_quadratic_W0_r0_scaled_read (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let m:=i38JetMk K 32
    let t:=m X
    let z:=m (C (a+b))
    let u:=m (C (1+a))
    let v:=m (quadraticJetCentre b (quadraticLiteralJet a b))
    let d:=m (C (quadraticW0Den:K))
    quadraticW0R0TapeDet t z=(8*d^13)*quadraticNormalizedResidual t u v 0 := by
  let m:=i38JetMk K 32
  let t:=m X
  let z:=m (C (a+b))
  let u:=m (C (1+a))
  let v:=m (quadraticJetCentre b (quadraticLiteralJet a b))
  let d:=m (C (quadraticW0Den:K))
  change quadraticW0R0TapeDet t z=(8*d^13)*quadraticNormalizedResidual t u v 0
  obtain ⟨h1,h2,h3⟩ := actual_quadratic_W0_r0_tape_columns a b ha hb
  exact quadratic_scaled_r0_of_three_columns t u v d _ _ _ h1 h2 h3

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
