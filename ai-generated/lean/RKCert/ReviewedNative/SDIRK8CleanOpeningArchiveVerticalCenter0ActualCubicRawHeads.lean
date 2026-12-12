module

public import RKCert.ReviewedNative.ValuationPrincipalCubicHeadAtActual
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0ProjectedHeadReads
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0HeadDiagonalResidue
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0CubicLift

@[expose] public section

/-! The residue of each actual cubic cofactor quotient is its
formal reciprocal candidate coefficient plus the same unknown
diagonal correction t times its literal centered derivative.
The proof asserts no existence of a new exact root in the
original field, and does not evaluate a third coefficient. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
open Polynomial
open VerticalCenter0TwoJet
open VerticalCenter0Model
open VerticalCenter0Head (rawZeroDiagonalPoly literal_zero_g_derivative literal_zero_g_map)
open _root_.RKResearch.Certified.ValuationFiniteJet

variable {R : Type*} [CommRing R]

noncomputable def fixedVCofactor (u v : R) (i : Fin 4) : R[X] :=
  archiveRawNormalizedR (X:R[X]) (C u) (C v) i

private theorem fixed_v_cofactor_eval (u v x : R) (i : Fin 4) :
    (fixedVCofactor u v i).eval x=archiveRawNormalizedR x u v i := by
  simpa only [fixedVCofactor,coe_evalRingHom,eval_X,eval_C] using
    archive_raw_normalized_R_map (evalRingHom x) (X:R[X]) (C u) (C v) i

private theorem fixed_v_derivative_read [IsLocalRing R] (u v a : R) (i : Fin 4)
    (small : IsLocalRing.residue R v=0) :
    IsLocalRing.residue R ((fixedVCofactor u v i).derivative.eval a)=
      IsLocalRing.residue R (literalZeroRawG u a i) := by
  let ρ:=IsLocalRing.residue R
  let f:=Polynomial.mapRingHom ρ
  let P:=fixedVCofactor u v i
  have ex : f (X:R[X])=(X:(IsLocalRing.ResidueField R)[X]) := Polynomial.map_X ρ
  have eu : f (C u)=C (ρ u) := Polynomial.map_C ρ
  have ev : f (C v)=0 := by
    change (C v).map ρ=0
    rw [Polynomial.map_C,small,C_0]
  have e : P.map ρ=rawZeroDiagonalPoly (ρ u) i := by
    change f (archiveRawNormalizedR (X:R[X]) (C u) (C v) i)=
      archiveRawNormalizedR (X:(IsLocalRing.ResidueField R)[X]) (C (ρ u)) 0 i
    rw [archive_raw_normalized_R_map f,ex,eu,ev]
  have de : P.derivative.map ρ=(rawZeroDiagonalPoly (ρ u) i).derivative :=
    (derivative_map P ρ).symm.trans
      (congrArg (fun A : (IsLocalRing.ResidueField R)[X]=>A.derivative) e)
  change ρ (P.derivative.eval a)=ρ (literalZeroRawG u a i)
  calc
    _=(P.derivative.map ρ).eval (ρ a) := (eval_map_apply ρ (p:=P.derivative) a).symm
    _=(rawZeroDiagonalPoly (ρ u) i).derivative.eval (ρ a) :=
      congrArg (fun A : (IsLocalRing.ResidueField R)[X]=>A.eval (ρ a)) de
    _=literalZeroRawG (ρ u) (ρ a) i := (literal_zero_g_derivative (ρ u) (ρ a) i).symm
    _=_ := (literal_zero_g_map ρ u a i).symm

private theorem formal_raw_cube [IsDomain R] [CharZero R] (a u half : R)
    (inv : (2:R)*half=1) (clean : u^2=1+2*u) (root : centerZeroCubic u a=0) :
    let G:=twoJetPoint (C a) (X:R[X])
    (X:R[X])^3∣rawZeroCofactorPath G u 0 ∧
      (X:R[X])^3∣rawZeroCofactorPath G u 1 := by
  have h2 : (2:R[X])*C half=1 := by
    simpa only [map_mul,map_ofNat,map_one] using congrArg (C : R→+*R[X]) inv
  have hc : (C u:R[X])^2=1+2*C u := by
    simpa only [map_pow,map_add,map_one,map_mul,map_ofNat] using congrArg (C : R→+*R[X]) clean
  have hr : centerZeroCubic (C u:R[X]) (C a)=0 := by
    rw [←center_zero_cubic_map (C : R→+*R[X]) u a,root,map_zero]
  exact center_zero_candidate_raw_R01_divisible (C a) (C u) (X:R[X]) (C half) h2 hc hr

/-- The same t occurs in both residue equalities. The input near
is the actual V³ proximity already obtained from the simple gate. -/
theorem actual_center_zero_cubic_raw_heads [IsDomain R] [CharZero R] [IsLocalRing R]
    (g u v a half t h₀ h₁ : R) (inv : (2:R)*half=1)
    (clean : u^2=1+2*u) (root : centerZeroCubic u a=0)
    (puncture : v≠0) (small : IsLocalRing.residue R v=0)
    (same : IsLocalRing.residue R g=IsLocalRing.residue R a)
    (near : g-twoJetPoint a v=v^3*t)
    (actual₀ : archiveRawNormalizedR g u v 0=v^3*h₀)
    (actual₁ : archiveRawNormalizedR g u v 1=v^3*h₁) :
    let ρ:=IsLocalRing.residue R
    let G:=twoJetPoint (C a) (X:R[X])
    ρ h₀=ρ ((rawZeroCofactorPath G u 0).coeff 3)+ρ t*ρ (literalZeroRawG u a 0) ∧
    ρ h₁=ρ ((rawZeroCofactorPath G u 1).coeff 3)+ρ t*ρ (literalZeroRawG u a 1) := by
  let ρ:=IsLocalRing.residue R
  let G:=twoJetPoint (C a) (X:R[X])
  let z:=twoJetPoint a v
  have evG : G.eval v=z := by
    simp only [G,z,twoJetPoint,eval_add,eval_mul,eval_pow,eval_C,eval_X]
  have za : ρ z=ρ a := by
    change ρ (twoJetPoint a v)=ρ a
    rw [map_two_jet_point,small]
    simp [twoJetPoint]
  have one (i : Fin 4) (h : R)
      (factor : (X:R[X])^3∣rawZeroCofactorPath G u i)
      (atG : archiveRawNormalizedR g u v i=v^3*h) :
      ρ h=ρ ((rawZeroCofactorPath G u i).coeff 3)+ρ t*ρ (literalZeroRawG u a i) := by
    have evZ : (rawZeroCofactorPath G u i).eval v=(fixedVCofactor u v i).eval z := by
      rw [raw_zero_cofactor_path_eval,evG,fixed_v_cofactor_eval]
    have evActual : (fixedVCofactor u v i).eval g=v^3*h := by
      rw [fixed_v_cofactor_eval,atG]
    have read:=principal_cubic_head_at_actual (fixedVCofactor u v i) (rawZeroCofactorPath G u i)
      g z a v t h puncture small (same.trans za.symm) za near factor evZ evActual
    rw [fixed_v_derivative_read u v a i small] at read
    exact read
  obtain ⟨H₀,H₁⟩:=formal_raw_cube a u half inv clean root
  exact ⟨one 0 h₀ H₀ actual₀,one 1 h₁ H₁ actual₁⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
