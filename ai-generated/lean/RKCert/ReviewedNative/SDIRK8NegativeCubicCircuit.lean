module

public import RKCert.ReviewedNative.PolynomialSyntheticList
public import RKCert.ReviewedNative.SDIRK8NegativeRepeatedPhysicalTrace
public import RKCert.ReviewedNative.SDIRK8EqualOpeningParityScales
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic
open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker IntegerPolyRootReplay.DiagonalGrid
open RegularClock.KroneckerSource Interpolation Expressions
open Polynomial Primitive MidpointFour
open scoped Polynomial

local infixl:65 " ⊞ " => Circuit.add
local infixl:65 " ⊟ " => Circuit.sub
local infixl:70 " ⊠ " => Circuit.mul

local instance : Add Circuit := ⟨Circuit.add⟩
local instance : Mul Circuit := ⟨Circuit.mul⟩
local instance : Neg Circuit := ⟨fun f=>.atom [] ⊟ f⟩
local instance (n : ℕ) : OfNat Circuit n := ⟨intC n⟩

local notation "lcplus" => PolynomialSyntheticList.plus
local notation "lcscale" => PolynomialSyntheticList.scale
local notation "lcmul" => PolynomialSyntheticList.times
local notation "lccut" => PolynomialSyntheticList.cut
local notation "lcpoly" => PolynomialSyntheticList.poly

def diagonalC : Circuit := .atom [0,1]
def openingC : Circuit := .y
def betaC : Circuit := intC 1 ⊞ intC 2 ⊠ openingC ⊟ powC openingC 2
def massC : Circuit := commonOpeningCircuit (massF diagonal .u)
def numCList : List Circuit :=
  let u:=openingC
  lcscale betaC
    [(u ⊟ intC 2)⊠(intC 4⊠powC u 2⊞u⊟intC 2),
     intC 3⊠(u⊟intC 1)⊠(powC u 2⊞intC 3⊠u⊟intC 2),
     intC (-3)⊠u⊠(u⊟intC 2)⊠(intC 2⊠u⊟intC 1),
     (u⊟intC 2)⊠powC (u⊟intC 1) 2]
def denCList : List Circuit :=
  let u:=openingC
  [(u⊟intC 2)⊠betaC⊠(intC 4⊠powC u 2⊞u⊟intC 2),
   powC u 5⊟intC 6⊠powC u 4⊞intC 8⊠powC u 3⊞intC 8⊠powC u 2⊟intC 3⊠u⊟intC 2]

def clockCList : List Circuit := [diagonalC,diagonalC]
def powerCList (p : List Circuit) : ℕ→List Circuit
  | 0 => [1]
  | n+1 => lcmul (powerCList p n) p

def quartCList : List Circuit := lcplus
  (lcplus (lcplus (lcplus [1] (lcscale (intC (-20)) clockCList))
    (lcscale (intC 90) (powerCList clockCList 2)))
    (lcscale (intC (-140)) (powerCList clockCList 3)))
    (lcscale (intC 70) (powerCList clockCList 4))

def fitCList (p : Fin 3→Circuit) : List Circuit := lcplus
  (lcplus [p 0] (lcscale (p 1) clockCList))
    (lcscale (p 2) (powerCList clockCList 2))

def rawZeroCList : List Circuit := lcplus
  (lcscale massC (lcmul (lcmul quartCList denCList) denCList))
  (lcscale (intC (-1)) (lcmul (lcmul (fitCList pC) numCList) denCList))
def rawOneCList : List Circuit := lcplus
  (lcmul (lcmul (fitCList dC) numCList) denCList)
  (lcscale (-massC) (lcmul numCList numCList))
def stripCList (p : List Circuit) : List Circuit :=
  lccut (intC 2⊠openingC) (lccut openingC (lccut 0 p))

def negativeCubicCList : List Circuit :=
  lcplus (lcscale (dC 2) (stripCList rawZeroCList))
    (lcscale (pC 2) (stripCList rawOneCList))

section Semantic
variable {K : Type*} [Field K] (g u : K)

local notation "rd" => Kronecker.value g u

private theorem zero_read : rd (0:Circuit)=0 := by
  change rd (intC 0)=0
  rw [intC_value,Int.cast_zero]
private theorem one_read : rd (1:Circuit)=1 := by
  change rd (intC 1)=1
  rw [intC_value,Int.cast_one]
private theorem add_read (p q : Circuit) : rd (p+q)=rd p+rd q := rfl
private theorem mul_read (p q : Circuit) : rd (p*q)=rd p*rd q := rfl
private theorem neg_read (p : Circuit) : rd (-p)=-rd p := by
  change IntegerPolyRootReplay.eval [] g-rd p=-rd p
  simp only [IntegerPolyRootReplay.eval,zero_sub]

private theorem diagonalC_read : rd diagonalC=g := by simp [Kronecker.value,diagonalC,IntegerPolyRootReplay.eval]
private theorem openingC_read : rd openingC=u := rfl
private theorem betaC_read : rd betaC=Primitive.B u := by
  simp only [betaC,Kronecker.value,intC_value,powC_value,openingC_read,Int.cast_ofNat,Int.cast_one,Primitive.B]

private theorem pC_read (i : Fin 3) : rd (pC i)=coefP false g u i := by
  simp only [pC,commonOpeningCircuit_value,p_value,diagonal_value,DiagonalGrid.read]
private theorem dC_read (i : Fin 3) : rd (dC i)=coefD false g u i := by
  simp only [dC,commonOpeningCircuit_value,d_value,diagonal_value,DiagonalGrid.read]
private theorem massC_read : rd massC=mass g u := by
  simp only [massC,commonOpeningCircuit_value,mass_value,diagonal_value,DiagonalGrid.read]

private theorem poly_add_read (p q : List Circuit) :
    lcpoly ((lcplus p q).map rd)=lcpoly (p.map rd)+lcpoly (q.map rd) := by
  rw [PolynomialSyntheticList.map_plus_of rd (add_read g u),PolynomialSyntheticList.poly_plus]

private theorem poly_mul_read (p q : List Circuit) :
    lcpoly ((lcmul p q).map rd)=lcpoly (p.map rd)*lcpoly (q.map rd) := by
  rw [PolynomialSyntheticList.map_times_of rd (add_read g u) (mul_read g u) (zero_read g u),
    PolynomialSyntheticList.poly_times]

private theorem poly_scale_read (a : Circuit) (p : List Circuit) :
    lcpoly ((lcscale a p).map rd)=C (rd a)*lcpoly (p.map rd) := by
  rw [PolynomialSyntheticList.map_scale_of rd (mul_read g u),PolynomialSyntheticList.poly_scale]

private theorem poly_power_read (p : List Circuit) (n : ℕ) :
    lcpoly ((powerCList p n).map rd)=(lcpoly (p.map rd))^n := by
  induction n with
  | zero => simp only [powerCList,List.map_cons,List.map_nil,one_read,PolynomialSyntheticList.poly,
      C_1,mul_zero,add_zero,pow_zero]
  | succ n ih => rw [powerCList,poly_mul_read,ih,pow_succ]

private theorem poly_clock_read : lcpoly (clockCList.map rd)=clock g := by
  simp only [clockCList,List.map_cons,List.map_nil,diagonalC_read,PolynomialSyntheticList.poly,
    mul_zero,add_zero,clock]
  ring

private theorem poly_quart_read : lcpoly (quartCList.map rd)=quartic g := by
  simp only [quartCList,poly_add_read,poly_scale_read,poly_power_read,poly_clock_read,
    List.map_cons,List.map_nil,PolynomialSyntheticList.poly,intC_value,one_read,mul_zero,
    add_zero,quartic,C_1,C_neg,C_ofNat,Int.cast_neg,Int.cast_ofNat]
  ring

private theorem poly_fit_read (a : Fin 3→Circuit) :
    lcpoly ((fitCList a).map rd)=poly g (fun j=>rd (a j)) := by
  simp only [fitCList,poly_add_read,poly_scale_read,poly_power_read,poly_clock_read,
    List.map_cons,List.map_nil,PolynomialSyntheticList.poly,mul_zero,add_zero,poly]

private theorem poly_n_read : lcpoly (numCList.map rd)=n u := by
  simp only [numCList,poly_scale_read,betaC_read,Kronecker.value,openingC_read,intC_value,powC_value,
    List.map_cons,List.map_nil,PolynomialSyntheticList.poly,mul_zero,add_zero,
    C_add,C_sub,C_mul,C_pow,Primitive.B,Polynomial.C_ofNat,C_neg,Int.cast_neg,Int.cast_ofNat,C_1,Int.cast_one,n,num]
  ring

private theorem poly_d_read : lcpoly (denCList.map rd)=d u := by
  simp only [denCList,betaC_read,Kronecker.value,openingC_read,intC_value,powC_value,
    List.map_cons,List.map_nil,PolynomialSyntheticList.poly,mul_zero,add_zero,
    C_add,C_sub,C_mul,C_pow,Primitive.B,Polynomial.C_ofNat,Int.cast_ofNat,C_1,d,den]
  ring

private theorem poly_raw_zero_read : lcpoly (rawZeroCList.map rd)=raw₀ g u := by
  simp only [rawZeroCList,poly_add_read,poly_scale_read,massC_read,poly_mul_read,poly_n_read,
    poly_d_read,poly_quart_read,poly_fit_read,pC_read,intC_value,Int.cast_neg,Int.cast_one,
    C_neg,C_1,PolynomialSimpleQuotient.quadratic,raw₀]
  ring

private theorem poly_raw_one_read : lcpoly (rawOneCList.map rd)=raw₁ g u := by
  simp only [rawOneCList,poly_add_read,poly_scale_read,massC_read,poly_mul_read,poly_n_read,
    poly_d_read,poly_fit_read,dC_read,neg_read,C_neg,PolynomialSimpleQuotient.quadratic,raw₁]
  ring

private theorem read_cut (a : Circuit) (p : List Circuit) :
    lcpoly ((lccut a p).map rd)=lcpoly (p.map rd) /ₘ (X-C (rd a)) := by
  rw [PolynomialSyntheticList.map_cut_of rd (add_read g u) (mul_read g u),PolynomialSyntheticList.poly_cut]

private theorem coefficient_poly_list (p : List K) (i : ℕ) :
    (lcpoly p).coeff i=p.getD i 0 := by
  induction p generalizing i with
  | nil=>simp only [PolynomialSyntheticList.poly,coeff_zero,List.getD_nil]
  | cons a p ih=>
    cases i with
    | zero=>simp only [PolynomialSyntheticList.poly,coeff_add,coeff_C_zero,coeff_X_mul_zero,
        add_zero,List.getD_cons_zero]
    | succ i=>simp only [PolynomialSyntheticList.poly,coeff_add,coeff_C_succ,coeff_X_mul,
        zero_add,List.getD_cons_succ,ih]

theorem cubic_list_read : lcpoly (negativeCubicCList.map rd)=negativeCubic g u := by
  simp only [negativeCubicCList,poly_add_read,poly_scale_read,stripCList,read_cut,
    poly_raw_zero_read,poly_raw_one_read,pC_read,dC_read,Kronecker.value,intC_value,
    Int.cast_ofNat,openingC_read,zero_read,negativeCubic,k₀,k₁,PolynomialSimpleQuotient.strip]

private theorem read_coefficient_map (p : List Circuit) (i : ℕ) :
    (p.map rd).getD i 0=rd (p.getD i 0) := by
  induction p generalizing i with
  | nil=>simp only [List.map_nil,List.getD_nil,zero_read]
  | cons a p ih=>
    cases i <;> simp only [List.map_cons,List.getD_cons_zero,List.getD_cons_succ,ih]

theorem negative_cubic_C_coeff (i : ℕ) :
    rd (negativeCubicCList.getD i 0)=(negativeCubic g u).coeff i := by
  rw [←cubic_list_read g u,coefficient_poly_list,read_coefficient_map]

end Semantic
end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic
