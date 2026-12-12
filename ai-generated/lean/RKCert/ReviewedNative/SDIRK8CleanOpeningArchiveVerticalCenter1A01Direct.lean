module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveHistoricalExactFits
public import Mathlib.Algebra.Polynomial.Coeff

@[expose] public section

/-! A direct, first-power-only read of the literal center-one
rear tangent. The original Kronecker tensor is not expanded into
a polynomial in two opening variables. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial RegularClock RegularClock.KroneckerSource

variable {R : Type*} [CommRing R]

/-- Horner with only the constant and linear slots. The argument
has slots x and dx; each atom may already have a linear slot. -/
def firstHorner (x dx : R) : List (R×R)→R×R
  | []=>(0,0)
  | p::t=>
    let q:=firstHorner x dx t
    (p.1+x*q.1,p.2+(x*q.2+dx*q.1))

def firstCoeffs (p : R[X]) : R×R := (p.coeff 0,p.coeff 1)

theorem first_coeffs_horner (x : R[X]) (p : List R[X]) :
    firstCoeffs (horner x p)=firstHorner (x.coeff 0) (x.coeff 1) (p.map firstCoeffs) := by
  induction p with
  | nil=>simp only [horner,firstCoeffs,List.map_nil,firstHorner,coeff_zero]
  | cons p t ih=>
    have h0 : (horner x t).coeff 0=
        (firstHorner (x.coeff 0) (x.coeff 1) (t.map firstCoeffs)).1 :=
      congrArg Prod.fst ih
    have h1 : (horner x t).coeff 1=
        (firstHorner (x.coeff 0) (x.coeff 1) (t.map firstCoeffs)).2 :=
      congrArg Prod.snd ih
    simp only [horner,firstCoeffs,List.map_cons,firstHorner,coeff_add,mul_coeff_zero,
      mul_coeff_one,h0,h1]

private theorem integer_eval_C (g : R) (f : IntegerPolyRootReplay.ZP) :
    IntegerPolyRootReplay.eval f (C g)=C (IntegerPolyRootReplay.eval f g) := by
  induction f with
  | nil=>simp only [IntegerPolyRootReplay.eval,map_zero]
  | cons a f ih=>simp only [IntegerPolyRootReplay.eval,ih,map_add,map_mul,map_intCast]

private theorem coefficient_atom (g : R) (f : IntegerPolyRootReplay.ZP) :
    firstCoeffs (IntegerPolyRootReplay.eval f (C g))=(IntegerPolyRootReplay.eval f g,0) := by
  rw [integer_eval_C]
  simp only [firstCoeffs,coeff_C_zero,coeff_C_of_ne_zero (Nat.one_ne_zero)]

def centerOneBlockFirst (g u : R) (t : List IntegerPolyRootReplay.ZP) : R×R :=
  firstHorner (u+1) 1 (t.map (fun f=>(IntegerPolyRootReplay.eval f g,0)))

private theorem center_one_block_read (g u : R) (t : List IntegerPolyRootReplay.ZP) :
    firstCoeffs (horner (C u+(X+C (1:R)))
      (t.map (fun f=>IntegerPolyRootReplay.eval f (C g))))=centerOneBlockFirst g u t := by
  have a0 : (C u+(X+C (1:R))).coeff 0=u+1 := by simp only [coeff_add,coeff_X_zero,coeff_C_zero,zero_add]
  have a1 : (C u+(X+C (1:R))).coeff 1=1 := by simp only [coeff_add,coeff_X_one,coeff_C_of_ne_zero (Nat.one_ne_zero),add_zero,zero_add]
  simp only [first_coeffs_horner,a0,a1,List.map_map,Function.comp_def,
    coefficient_atom,centerOneBlockFirst]

/-- Since v=1+Y, the sum argument has slots (u+1,1), and the
product argument has slots (u,u). Neither g nor u moves here. -/
def centerOneTensorFirst (g u : R) (t : List (List IntegerPolyRootReplay.ZP)) : R×R :=
  firstHorner u u (t.map (centerOneBlockFirst g u))

theorem center_one_tensor_first_read (g u : R) (t : List (List IntegerPolyRootReplay.ZP)) :
    firstCoeffs (tensorValue (C g) (C u+(X+C (1:R))) (C u*(X+C (1:R))) t)=
      centerOneTensorFirst g u t := by
  have b0 : (C u*(X+C (1:R))).coeff 0=u := by simp only [coeff_add,coeff_C_mul,coeff_X_zero,coeff_C_zero,zero_add,mul_one]
  have b1 : (C u*(X+C (1:R))).coeff 1=u := by
    simp only [coeff_add,coeff_C_mul,coeff_X_one,coeff_C_of_ne_zero (Nat.one_ne_zero),add_zero,mul_one]
  rw [tensorValue,first_coeffs_horner,b0,b1]
  simp only [List.map_map,Function.comp_def,center_one_block_read,centerOneTensorFirst]

def centerOneUnscaledA01 (g u : R) : R :=
  (centerOneTensorFirst g u SymmetricSource.coefficients).2

/-- A01 for the unprimitive historical gate. The positive tensor
normalization is retained; this is not the raw-gate derivative. -/
def centerOneA01 (g u : R) : R :=
  (2:R)^46*7^4*centerOneUnscaledA01 g u

theorem center_one_A01_read (g u : R) :
    (historicalUnprimitiveGate (C g) (C u) (X+C (1:R))).coeff 1=
      centerOneA01 g u := by
  have scale : (2:R[X])^46*7^4=C ((2:R)^46*7^4) := by
    simp only [map_pow,map_mul,map_ofNat]
  have read : (tensorValue (C g) (C u+(X+C (1:R))) (C u*(X+C (1:R)))
      SymmetricSource.coefficients).coeff 1=centerOneUnscaledA01 g u :=
    congrArg Prod.snd (center_one_tensor_first_read g u SymmetricSource.coefficients)
  unfold historicalUnprimitiveGate centerOneA01
  rw [scale,coeff_C_mul,read]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
