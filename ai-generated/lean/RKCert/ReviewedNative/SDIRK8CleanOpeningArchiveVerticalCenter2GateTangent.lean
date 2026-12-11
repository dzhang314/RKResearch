module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2GateHasse
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Only the first formal coefficient of the paid diagonal path.
At literal center V=2, the two zero raw cofactors yield the exact
tangent relation between their first coefficients and R₂,R₃.
No individual derivative or cofactor coefficient is evaluated. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Model
open Polynomial _root_.RKResearch.Certified.ValuationFiniteJet
open ArchiveQ0.ExteriorPencil.ReducedDeck

variable {R : Type*} [CommRing R]

private theorem outer_cut (p : BiPoly R) (f : R[X]→+*R[X]) :
    p.eval₂ f X=f (p.coeff 0)+X*p.divX.eval₂ f X := by
  calc
    _=(X*p.divX+C (p.coeff 0)).eval₂ f X :=
      congrArg (fun q : BiPoly R=>q.eval₂ f X) (X_mul_divX_add p).symm
    _=_ := by
      simp only [eval₂_add,eval₂_mul,eval₂_X,eval₂_C]
      exact add_comm _ _

private theorem comp_coeff_zero (p d : R[X]) (hz : d.eval 0=0) :
    (p.comp d).coeff 0=p.coeff 0 := by
  simp only [coeff_zero_eq_eval_zero,eval_comp,hz]

private theorem inner_cut (p d : R[X]) :
    p.comp d=d*(p.divX.comp d)+C (p.coeff 0) := by
  calc
    _=(X*p.divX+C (p.coeff 0)).comp d :=
      congrArg (fun q : R[X]=>q.comp d) (X_mul_divX_add p).symm
    _=_ := by rw [add_comp,mul_comp,X_comp,C_comp]

private theorem comp_line_coeff_one (p : R[X]) (s t : R) :
    (p.comp (X*(C s+X*C t))).coeff 1=s*p.coeff 1 := by
  let d : R[X]:=X*(C s+X*C t)
  have dz : d.eval 0=0 := by simp [d]
  have c0 : (C s+X*C t).coeff 0=s := by simp
  have c1 : (C (p.coeff 0)).coeff 1=0 := by simp
  change (p.comp d).coeff 1=_
  rw [inner_cut,coeff_add,c1,add_zero]
  change ((X*(C s+X*C t))*(p.divX.comp d)).coeff 1=_
  rw [mul_assoc,coeff_X_mul,mul_coeff_zero,c0,comp_coeff_zero _ _ dz,coeff_divX]

theorem bivar_curve_coeff_one (p : BiPoly R) (s t : R) :
    (p.eval₂ (compRingHom (X*(C s+X*C t))) X).coeff 1=
      s*mixedCoeff p 1 0+mixedCoeff p 0 1 := by
  let d : R[X]:=X*(C s+X*C t)
  let f:=compRingHom d
  have dz : d.eval 0=0 := by simp [d]
  have o0 (q : BiPoly R) : (q.eval₂ f X).coeff 0=mixedCoeff q 0 0 := by
    unfold mixedCoeff
    rw [outer_cut,coeff_add,coeff_X_mul_zero,add_zero]
    exact comp_coeff_zero (q.coeff 0) d dz
  have i1 : (f (p.coeff 0)).coeff 1=s*mixedCoeff p 1 0 :=
    comp_line_coeff_one (p.coeff 0) s t
  change (p.eval₂ f X).coeff 1=_
  rw [outer_cut,coeff_add,coeff_X_mul,i1,o0]
  simp only [mixedCoeff,coeff_divX]

private theorem centered_bivar_curve (p : BiPoly R) (a b : R) (d : R[X]) :
    (centered p a b).eval₂ (compRingHom d) X=
      p.eval₂ (compRingHom (d+C a)) (X+C b) := by
  have h : (compRingHom d).comp (taylorAlgHom a).toRingHom=compRingHom (d+C a) := by
    apply RingHom.ext
    intro q
    change (taylor a q).comp d=q.comp (d+C a)
    rw [taylor_apply,Polynomial.comp_assoc,add_comp,X_comp,C_comp]
  rw [centered,eval₂_map,h,taylor_apply,eval₂_comp]
  simp only [eval₂_add,eval₂_X,eval₂_C,coe_compRingHom_apply,C_comp]

private theorem raw_gate_bivar_curve (u : R) (g v : R[X]) :
    (rawGateBi u).eval₂ (compRingHom g) v=rawGate g (C u) v := by
  simpa only [rawGateBi,coe_eval₂RingHom,eval₂_C,eval₂_X,coe_compRingHom_apply,
    X_comp,C_comp] using
    raw_gate_map (eval₂RingHom (compRingHom g) v) (C (X:R[X])) (C (C u)) (X:(R[X])[X])

/-- The first formal coefficient vanishes by just the defining
slope equation. This avoids reading either cofactor partial. -/
theorem center_two_gate_first_coefficient (u a w : R)
    (inverse : w*(rawGatePoly u (2:R)).derivative.eval a=1) :
    (rawGate (rawGateSecondPath u a w) (C u) (X+C (2:R))).coeff 1=0 := by
  let E:=centeredRawGate u a
  let s:=secondSlope E w
  let t:=secondBend E w
  let d : R[X]:=X*(C s+X*C t)
  have hg : rawGateSecondPath u a w=d+C a := by
    change C a+C s*X+C t*X^2=X*(C s+X*C t)+C a
    ring
  have e : rawGate (rawGateSecondPath u a w) (C u) (X+C (2:R))=
      E.eval₂ (compRingHom d) X := by
    rw [hg,←raw_gate_bivar_curve]
    exact (centered_bivar_curve (rawGateBi u) a (2:R) d).symm
  have iw : w*mixedCoeff E 1 0=1 := by
    change w*mixedCoeff (centeredRawGate u a) 1 0=1
    rwa [centered_raw_gate_first]
  rw [e]
  change (E.eval₂ (compRingHom (X*(C s+X*C t))) X).coeff 1=0
  rw [bivar_curve_coeff_one]
  change (-w*mixedCoeff E 0 1)*mixedCoeff E 1 0+mixedCoeff E 0 1=0
  linear_combination -(mixedCoeff E 0 1)*iw

noncomputable def rawCofactorPath (G : R[X]) (u : R) (i : Fin 4) : R[X] :=
  archiveRawNormalizedR G (C u) (X+C (2:R)) i

theorem raw_cofactor_path_eval (G : R[X]) (u x : R) (i : Fin 4) :
    (rawCofactorPath G u i).eval x=archiveRawNormalizedR (G.eval x) u (x+2) i := by
  let f:=evalRingHom x
  have hg : f G=G.eval x := rfl
  have hu : f (C u)=u := by
    change (C u).eval x=u
    exact eval_C
  have hv : f ((X:R[X])+C (2:R))=x+2 := by
    change ((X:R[X])+C (2:R)).eval x=x+2
    rw [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
  change f (archiveRawNormalizedR G (C u) (X+C (2:R)) i)=_
  rw [archive_raw_normalized_R_map f,hg,hu,hv]

theorem raw_cofactor_path_constant (G : R[X]) (u : R) (i : Fin 4) :
    (rawCofactorPath G u i).coeff 0=archiveRawNormalizedR (G.eval 0) u (2:R) i := by
  rw [coeff_zero_eq_eval_zero,raw_cofactor_path_eval,zero_add]

private theorem coeff_one_mul (p q : R[X]) :
    (p*q).coeff 1=p.coeff 1*q.coeff 0+p.coeff 0*q.coeff 1 := by
  have e:=congrArg (fun f : R[X]=>f.coeff 0) (derivative_mul (f:=p) (g:=q))
  simpa only [coeff_add,mul_coeff_zero,coeff_derivative,Nat.cast_zero,zero_add,Nat.cast_one,mul_one] using e

/-- Formal h_i=r_i'(0) here means coefficient 1 of the actual raw
cofactor evaluated along the exact Hasse path, not a supplied table. -/
theorem center_two_gate_tangent (u a w : R)
    (inverse : w*(rawGatePoly u (2:R)).derivative.eval a=1)
    (zero0 : archiveRawNormalizedR a u (2:R) 0=0)
    (zero1 : archiveRawNormalizedR a u (2:R) 1=0) :
    let r:=rawCofactorPath (rawGateSecondPath u a w) u
    (r 1).coeff 1*archiveRawNormalizedR a u (2:R) 2=
      (r 0).coeff 1*archiveRawNormalizedR a u (2:R) 3 := by
  let G:=rawGateSecondPath u a w
  let r:=rawCofactorPath G u
  have e:=center_two_gate_first_coefficient u a w inverse
  change (r 0*r 3-r 1*r 2).coeff 1=0 at e
  have h (i : Fin 4) : (r i).coeff 0=archiveRawNormalizedR a u (2:R) i := by
    change (rawCofactorPath G u i).coeff 0=_
    rw [raw_cofactor_path_constant]
    simp only [G,raw_gate_second_path_constant]
  simp only [coeff_sub,coeff_one_mul,h,zero0,zero1,zero_mul,add_zero] at e
  exact (sub_eq_zero.mp e).symm

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Model
