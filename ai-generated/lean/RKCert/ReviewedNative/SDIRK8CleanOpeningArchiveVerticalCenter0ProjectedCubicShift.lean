module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0FixedSideProjection
public import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.Ring

@[expose] public section

/-! Compare the two formal diagonal candidates without changing
the actual diagonal. A cubic perturbation sees only the single
first derivative at the centered diagonal and opening zero. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
open Polynomial SmallProjectiveCubicCut SegreProjectedHead
open ArchiveQ0.ExteriorPencil.ConstantColumns (mapColumn)
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (add scale)

variable {R : Type*} [CommRing R]

/-- Change the inner diagonal by X³ times a constant, holding
the outer opening formal. The square of the perturbation
cannot contribute to coefficient three. -/
theorem coeff_three_nested_cubic_shift (P : Polynomial R[X]) (G : R[X]) (a d : R)
    (center : G.eval 0=a) :
    (P.eval (G+(X:R[X])^3*C d)).coeff 3=
      (P.eval G).coeff 3+d*((P.map (evalRingHom (0:R))).derivative.eval a) := by
  let D:=(X:R[X])^3*C d
  let E : R[X]→+*R:=evalRingHom 0
  obtain ⟨b,hb⟩:=exists_mul_sq_add_linear_part_eq_eval_add P G D
  have term₂ : (b*D^2).coeff 3=0 := by
    have factor : b*D^2=(X:R[X])^6*(b*(C d)^2) := by dsimp only [D]; ring
    rw [factor,coeff_X_pow_mul',ite_eq_right (by decide : ¬ (6:ℕ)≤3)]
  have term₁ : (P.derivative.eval G*D).coeff 3=
      d*((P.map E).derivative.eval a) := by
    have factor : P.derivative.eval G*D=(X:R[X])^3*(C d*P.derivative.eval G) := by
      dsimp only [D]
      ring
    have coeff : ((X:R[X])^3*(C d*P.derivative.eval G)).coeff 3=
        (C d*P.derivative.eval G).coeff 0 := by
      simpa only [Nat.zero_add] using coeff_X_pow_mul (C d*P.derivative.eval G) 3 0
    have eG : E G=a := center
    have deriv : E (P.derivative.eval G)=(P.map E).derivative.eval a := by
      calc
        _=(P.derivative.map E).eval (E G) := (eval_map_apply E (p:=P.derivative) G).symm
        _=_ := by rw [derivative_map,eG]
    rw [factor,coeff,coeff_C_mul,coeff_zero_eq_eval_zero]
    exact congrArg (fun x=>d*x) deriv
  change (P.eval (G+D)).coeff 3=(P.eval G).coeff 3+d*((P.map E).derivative.eval a)
  rw [←hb,coeff_add,coeff_add,term₂,term₁,zero_add,add_comm]

omit [CommRing R] in
private theorem bump_col_eq (p q : Segre.Col R) (a : p.a=q.a) (b : p.b=q.b) (c : p.c=q.c) : p=q := by
  cases p
  cases q
  simp_all

/-- In particular, take G to be the two-jet reciprocal candidate
and d=a⁴. The difference of projected third coefficients is
only a⁴ times the diagonal projected slope already paid. -/
theorem fixed_side_coeff_three_cubic_shift (a u r s d : R) (G : R[X])
    (center : G.eval 0=a) :
    headCoeff (fixedSideProjection (G+(X:R[X])^3*C d) (C u) X (C r) (C s)) 3=
      add (headCoeff (fixedSideProjection G (C u) X (C r) (C s)) 3)
        (scale d (headCoeff (fixedSideDiagonal a u r s) 1)) := by
  let P : Segre.Col (Polynomial R[X]):=fixedSideProjection X (C (C u)) (C (X:R[X])) (C (C r)) (C (C s))
  let E : R[X]→+*R:=evalRingHom 0
  let f := Polynomial.mapRingHom E
  let Q:=fixedSideProjection (X:R[X]) (C u) 0 (C r) (C s)
  let t : R[X]→+*R[X]:=(taylorAlgHom a).toRingHom
  have pEval (z : R[X]) :
      mapColumn (evalRingHom z) P=fixedSideProjection z (C u) X (C r) (C s) := by
    simp only [P,fixed_side_projection_map,coe_evalRingHom,eval_X,eval_C]
  have fx : f (X:Polynomial R[X])=(X:R[X]) := Polynomial.map_X _
  have fc (z : R[X]) : f (C z)=C (z.eval 0) := Polynomial.map_C E
  have pQ : mapColumn f P=Q := by
    simp only [P,Q,fixed_side_projection_map,fx,fc,eval_C,eval_X,C_0]
  have tx : t (X:R[X])=X+C a := taylor_X a
  have tc (z : R) : t (C z)=C z := taylor_C a z
  have qTaylor : mapColumn t Q=fixedSideDiagonal a u r s := by
    simp only [Q,fixedSideDiagonal,fixed_side_projection_map,tx,tc,map_zero]
  rw [←pEval (G+(X:R[X])^3*C d),←pEval G,←qTaylor,←pQ]
  apply bump_col_eq
  · change (P.a.eval (G+(X:R[X])^3*C d)).coeff 3=(P.a.eval G).coeff 3+
      d*(taylor a (P.a.map E)).coeff 1
    rw [taylor_coeff_one]
    exact coeff_three_nested_cubic_shift P.a G a d center
  · change (P.b.eval (G+(X:R[X])^3*C d)).coeff 3=(P.b.eval G).coeff 3+
      d*(taylor a (P.b.map E)).coeff 1
    rw [taylor_coeff_one]
    exact coeff_three_nested_cubic_shift P.b G a d center
  · change (P.c.eval (G+(X:R[X])^3*C d)).coeff 3=(P.c.eval G).coeff 3+
      d*(taylor a (P.c.map E)).coeff 1
    rw [taylor_coeff_one]
    exact coeff_three_nested_cubic_shift P.c G a d center

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
