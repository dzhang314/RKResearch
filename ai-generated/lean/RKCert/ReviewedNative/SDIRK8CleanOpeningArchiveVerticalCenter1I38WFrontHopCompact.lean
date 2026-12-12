module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ProjectionExpr
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! A single strict W-hop projection at rear slot 3 becomes a
quartic in g at the exact clean front. Temporal degree 2 then
uses two small Horner scalars and two terminal products. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial SmallProjectiveCubicCut ArchiveQ0 IntegralWord

variable {R : Type*} [CommRing R]

def i38Hop3Coeffs (u : R) : Fin 5→R :=
  ![4*u-8,144-96*u,-560+1008*u,-672-5376*u,3360+10080*u]

def i38Hop3Flat (g u : R) : R :=
  i38Hop3Coeffs u 0+i38Hop3Coeffs u 1*g+i38Hop3Coeffs u 2*g^2+
    i38Hop3Coeffs u 3*g^3+i38Hop3Coeffs u 4*g^4

theorem i38_strict_W_hop3_compact (g u : R) (clean : u^2=1+2*u) :
    dotFour (rearHop g u) (fun i=>historicalKernel g .strict i 3)=i38Hop3Flat g u := by
  have c₀ : a0 g u=(2+6*u)*g^2 := by
    rw [a0,clean]
    linear_combination (4*g^2)*clean
  have u₁ : (2*u-1)*(u-2)=4-u := by linear_combination 2*clean
  have c₁ : a1 g u=(2-4*u)*g := by
    calc
      _=(-2*g*u)*((2*u-1)*(u-2)) := by unfold a1; ring
      _=_ := by rw [u₁]; linear_combination (2*g)*clean
  have u₂ : (u-1)^2=2 := by linear_combination clean
  have c₂ : a2 u=4*u-8 := by rw [a2,u₂]; ring
  norm_num [dotFour,historicalKernel,rearHop,c₀,c₁,c₂,mass,Nat.factorial,
    i38Hop3Flat,i38Hop3Coeffs]
  ring

private theorem coeff_mul_two (P Q : R[X]) :
    (P*Q).coeff 2=P.coeff 0*Q.coeff 2+P.coeff 1*Q.coeff 1+P.coeff 2*Q.coeff 0 := by
  rw [Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ]

private theorem coeff_square_two (P : R[X]) :
    (P^2).coeff 2=2*P.coeff 0*P.coeff 2+(P.coeff 1)^2 := by
  rw [pow_two,coeff_mul_two]
  ring

private theorem coeff_cube_two (P : R[X]) :
    (P^3).coeff 2=3*(P.coeff 0)^2*P.coeff 2+3*P.coeff 0*(P.coeff 1)^2 := by
  have e : P^3=P^2*P := by rw [←pow_succ]
  rw [e,coeff_mul_two]
  rw [coeff_square_two]
  simp only [pow_two P,mul_coeff_zero,mul_coeff_one]
  ring

private theorem coeff_fourth_two (P : R[X]) :
    (P^4).coeff 2=4*(P.coeff 0)^3*P.coeff 2+6*(P.coeff 0)^2*(P.coeff 1)^2 := by
  have e : P^4=P^2*P^2 := by rw [←pow_add]
  rw [e,coeff_mul_two]
  rw [coeff_square_two]
  simp only [pow_two P,mul_coeff_zero,mul_coeff_one]
  ring

def i38Hop3D1 (x u : R) : R :=
  ((4*i38Hop3Coeffs u 4*x+3*i38Hop3Coeffs u 3)*x+2*i38Hop3Coeffs u 2)*x+
    i38Hop3Coeffs u 1

def i38Hop3D2 (x u : R) : R :=
  (6*i38Hop3Coeffs u 4*x+3*i38Hop3Coeffs u 3)*x+i38Hop3Coeffs u 2

theorem i38_strict_W_hop3_coeff_two (P : R[X]) (u : R) (clean : u^2=1+2*u) :
    (dotFour (rearHop P (C u)) (fun i=>historicalKernel P .strict i 3)).coeff 2=
      i38Hop3D1 (P.coeff 0) u*P.coeff 2+i38Hop3D2 (P.coeff 0) u*(P.coeff 1)^2 := by
  have cu : (C u)^2=1+2*C u := by
    simpa only [map_pow,map_add,map_one,map_mul,map_ofNat] using congrArg (C : R→+*R[X]) clean
  have read (i : Fin 5) : i38Hop3Coeffs (C u) i=C (i38Hop3Coeffs u i) := by
    fin_cases i <;> simp [i38Hop3Coeffs,map_ofNat]
  rw [i38_strict_W_hop3_compact P (C u) cu]
  simp only [i38Hop3Flat,read,coeff_add,coeff_C_succ,zero_add,coeff_C_mul,
    coeff_square_two,coeff_cube_two,coeff_fourth_two,i38Hop3D1,i38Hop3D2]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
