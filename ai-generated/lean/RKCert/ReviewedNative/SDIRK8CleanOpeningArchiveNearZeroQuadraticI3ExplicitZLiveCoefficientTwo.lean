module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ExplicitZFormalCenter
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ExplicitCorePolynomialSlope
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ExplicitTimeMap
import Mathlib.Tactic.Ring

@[expose] public section

/-! Substituting physical X for the formal explicit time. The
three summands at physical coefficient two retain all live
parameter variation. The formal tail is explicitly X³ times a
polynomial after substitution, not a cancelled quotient. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open Polynomial SmallProjectiveCubicCut
variable {R : Type*} [CommRing R]

private theorem i3_eval_three_coefficients (p : R[X]) (t : R) :
    p.eval t=p.coeff 0+t*p.coeff 1+t^2*p.coeff 2+t^3*(p.divX.divX.divX).eval t := by
  let f:=evalRingHom t
  have a:=congrArg f (X_mul_divX_add p)
  have b:=congrArg f (X_mul_divX_add p.divX)
  have c:=congrArg f (X_mul_divX_add p.divX.divX)
  simp only [map_add,map_mul,f,coe_evalRingHom,eval_X,eval_C,coeff_divX] at a b c
  rw [←a,←b,←c]
  ring

private theorem i3_formal_Z_live_low (d m n l Q2 Lx Lz P F : R) (a b : Pair R)
    (w : Fin 3→R) (V : Fin 6→R) :
    let h:=quadraticI3GradedRearCubic d V
    let Z:=quadraticI3FormalZ m n l Q2 Lx Lz P F a b h
    Z.coeff 0=(quadraticI3ExplicitCoreRow 0 d m n l Q2 Lx Lz P F a b w V).z ∧
      Z.coeff 1=quadraticI3ExplicitZSlope m n l Q2 Lx Lz P F a b h := by
  let h:=quadraticI3GradedRearCubic d V
  let Z:=quadraticI3FormalZ m n l Q2 Lx Lz P F a b h
  let z0:=(quadraticI3ExplicitCoreRow 0 d m n l Q2 Lx Lz P F a b w V).z
  let s:=quadraticI3ExplicitZSlope m n l Q2 Lx Lz P F a b h
  let B:=archiveMapPair (C:R→+*R[X]) a
  let D:=archiveMapPair (C:R→+*R[X]) b
  let W:=fun i=>C (w i)
  let P0:=fun i=>C (V i)
  let H:=quadraticI3GradedRearCubic (C d) P0
  let r:=fun t=>quadraticI3ExplicitCoreRow t (C d) (C m) (C n) (C l) (C Q2)
    (C Lx) (C Lz) (C P) (C F) B D W P0
  have Hm : (fun i=>C (h i))=H := i3_explicit_cubic_map (C:R→+*R[X]) d V
  have eZ : Z=(r X).z := by
    change quadraticI3ZExplicitValue X (C m) (C n) (C l) (C Q2)
      (C Lx) (C Lz) (C P) (C F) B D (fun i=>C (h i))=
      quadraticI3ZExplicitValue X (C m) (C n) (C l) (C Q2) (C Lx) (C Lz) (C P) (C F) B D H
    rw [Hm]
  have er0 : (r 0).z=C z0 := by
    have e:=congrArg (fun p : Pair R[X]=>p.z)
      (quadratic_I3_explicit_core_row_map (C:R→+*R[X]) 0 d m n l Q2 Lx Lz P F a b w V)
    change C z0=(r (C 0)).z at e
    rw [map_zero] at e
    exact e.symm
  have er1 : quadraticI3ExplicitZSlope (C m) (C n) (C l) (C Q2) (C Lx) (C Lz)
      (C P) (C F) B D H=C s := by
    symm
    change C (quadraticI3ExplicitZSlope m n l Q2 Lx Lz P F a b h)=_
    rw [quadratic_I3_explicit_Z_slope_map,Hm]
  change Z.coeff 0=z0 ∧ Z.coeff 1=s
  constructor
  · rw [coeff_zero_eq_eval_zero]
    exact quadratic_I3_formal_Z_eval 0 m n l Q2 Lx Lz P F a b h
  · have ee : (r X).z.coeff 1=(r 0).z.coeff 1+
        (quadraticI3ExplicitZSlope (C m) (C n) (C l) (C Q2) (C Lx) (C Lz)
          (C P) (C F) B D H).coeff 0 :=
      quadratic_I3_explicit_Z_coeff_one (C d) (C m) (C n) (C l) (C Q2)
        (C Lx) (C Lz) (C P) (C F) B D W P0
    rw [eZ,ee,er0,er1,coeff_C_succ,coeff_C_zero,zero_add]

theorem quadratic_I3_explicit_Z_coeff_two (d m n l Q2 Lx Lz P F : R[X])
    (a b : Pair R[X]) (w : Fin 3→R[X]) (V : Fin 6→R[X]) :
    let h:=quadraticI3GradedRearCubic d V
    let Z:=quadraticI3FormalZ m n l Q2 Lx Lz P F a b h
    (quadraticI3ExplicitCoreRow X d m n l Q2 Lx Lz P F a b w V).z.coeff 2=
      (quadraticI3ExplicitCoreRow 0 d m n l Q2 Lx Lz P F a b w V).z.coeff 2+
      (quadraticI3ExplicitZSlope m n l Q2 Lx Lz P F a b h).coeff 1+(Z.coeff 2).coeff 0 := by
  let h:=quadraticI3GradedRearCubic d V
  let Z:=quadraticI3FormalZ m n l Q2 Lx Lz P F a b h
  have ev : Z.eval (X:R[X])=(quadraticI3ExplicitCoreRow X d m n l Q2 Lx Lz P F a b w V).z :=
    quadratic_I3_formal_Z_eval X m n l Q2 Lx Lz P F a b h
  obtain ⟨z0,z1⟩:=i3_formal_Z_live_low d m n l Q2 Lx Lz P F a b w V
  change Z.coeff 0=(quadraticI3ExplicitCoreRow 0 d m n l Q2 Lx Lz P F a b w V).z at z0
  change Z.coeff 1=quadraticI3ExplicitZSlope m n l Q2 Lx Lz P F a b h at z1
  have h1 : ((X:R[X])*Z.coeff 1).coeff 2=(Z.coeff 1).coeff 1 := coeff_X_mul _ 1
  have h2 : ((X:R[X])^2*Z.coeff 2).coeff 2=(Z.coeff 2).coeff 0 := coeff_X_pow_mul _ 2 0
  have htail : (X:R[X])^3∣(X:R[X])^3*(Z.divX.divX.divX).eval X := ⟨_,rfl⟩
  have ht : ((X:R[X])^3*(Z.divX.divX.divX).eval X).coeff 2=0 :=
    X_pow_dvd_iff.mp htail 2 (by decide)
  change (quadraticI3ExplicitCoreRow X d m n l Q2 Lx Lz P F a b w V).z.coeff 2=_
  rw [←ev,i3_eval_three_coefficients]
  simp only [coeff_add,ht,add_zero]
  rw [h1,h2,z0,z1]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
