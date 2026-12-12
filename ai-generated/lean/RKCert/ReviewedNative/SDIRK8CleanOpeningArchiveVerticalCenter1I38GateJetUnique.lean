module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38MonicGate
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring

@[expose] public section

/-! Two formal solutions with the same rear polynomial and the
same simple constant root have the same finite jet. This uses
only the named derivative unit and polynomial divisibility,
not exact equality of the two paths. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial _root_.RKResearch.Certified.ValuationFiniteJet
open VerticalCenter2Model (rawGate rawGatePoly raw_gate_poly_eval raw_gate_poly_map)

variable {R : Type*} [CommRing R]

private theorem i38_X_coprime_of_unit_constant (P : R[X]) (h : IsUnit (P.eval 0)) :
    IsCoprime (X:R[X]) P := by
  obtain ⟨c,hc⟩:=isUnit_iff_exists_inv'.mp h
  refine ⟨-C c*P.divX,C c,?_⟩
  have cut : (X:R[X])*P.divX+C (P.eval 0)=P := by
    rw [←coeff_zero_eq_eval_zero]
    exact X_mul_divX_add P
  calc
    _=(-C c*P.divX)*X+C c*(X*P.divX+C (P.eval 0)) :=
      congrArg (fun F : R[X]=> (-C c*P.divX)*X+C c*F) cut.symm
    _=C (c*(P.eval 0)) := by rw [map_mul]; ring
    _=1 := by rw [hc,map_one]

theorem i38_formal_gate_jet_unique (a u : R) (G H V : R[X]) (n : ℕ)
    (g₀ : G.eval 0=a) (h₀ : H.eval 0=a) (v₀ : V.eval 0=1)
    (slope : IsUnit (i38MonicScale a u))
    (fitG : (X:R[X])^n∣rawGate G (C u) V)
    (fitH : (X:R[X])^n∣rawGate H (C u) V) :
    (X:R[X])^n∣G-H := by
  let S:=rawGatePoly (C u) V
  let f:=evalRingHom (0:R)
  obtain ⟨p,diff,diag⟩:=divided_difference S H
  have p₀ : (p.eval G).eval 0=(p.eval H).eval 0 := by
    change f (p.eval G)=f (p.eval H)
    rw [←eval_map_apply,←eval_map_apply]
    change (p.map f).eval (G.eval 0)=(p.map f).eval (H.eval 0)
    rw [g₀,h₀]
  have evalS : S.map f=rawGatePoly u (1:R) := by
    simpa only [S,f,coe_evalRingHom,eval_C,v₀] using raw_gate_poly_map f (C u) V
  have sd : (S.derivative.eval H).eval 0=i38MonicScale a u := by
    change f (S.derivative.eval H)=_
    rw [←eval_map_apply,←derivative_map,evalS]
    change (rawGatePoly u (1:R)).derivative.eval (H.eval 0)=
      (rawGatePoly u (1:R)).derivative.eval a
    rw [h₀]
  have live : IsUnit ((p.eval G).eval 0) := by rw [p₀,diag,sd]; exact slope
  have gfit : (X:R[X])^n∣S.eval G := by dsimp only [S]; rw [raw_gate_poly_eval]; exact fitG
  have hfit : (X:R[X])^n∣S.eval H := by dsimp only [S]; rw [raw_gate_poly_eval]; exact fitH
  have dvd : (X:R[X])^n∣(G-H)*p.eval G := by
    rw [←diff G]
    exact dvd_sub gfit hfit
  exact ((i38_X_coprime_of_unit_constant (p.eval G) live).pow_left).dvd_of_dvd_mul_right dvd

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
