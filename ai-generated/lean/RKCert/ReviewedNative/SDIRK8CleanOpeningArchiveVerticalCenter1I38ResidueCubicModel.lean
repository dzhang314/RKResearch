module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueReplayData
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ScaleUnit
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/-! The oriented finite cubic computation may be read at any
actual root in the target residue. No field structure on the
coefficient-vector model and no irreducibility are used. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial MonicCoefficientModel
open VerticalCenter1Model (centerOneCubic)

local instance : Fact (1<1031) := ⟨by decide⟩

def i38ResidueCubicTail : Fin 3→ZMod 1031 := ![-849,-677,-798]
abbrev I38ResidueCubic := Model (n:=2) i38ResidueCubicTail

def i38CubicPack (t : I38ResidueTriple) : I38ResidueCubic :=
  ofCoeffs ![(t.1:ZMod 1031),(t.2.1:ZMod 1031),(t.2.2:ZMod 1031)]

def i38CubicGenerator : I38ResidueCubic := generator

noncomputable def i38CubicA : I38ResidueCubic :=
  (876:I38ResidueCubic)*i38CubicGenerator

variable {S : Type*} [CommRing S] [Nontrivial S]

noncomputable def i38ResidueBaseHom (hp : (1031:S)=0) : ZMod 1031→+*S := by
  letI : CharP S 1031 :=
    (CharP.charP_iff_prime_eq_zero (R:=S) (by norm_num : Nat.Prime 1031)).2 hp
  exact ZMod.castHom (dvd_refl 1031) S

private theorem i38_cubic_monic_read (f : ZMod 1031→+*S) (x : S) :
    (MonicCoefficientModel.modulus i38ResidueCubicTail).eval₂ f x=
      x^3+798*x^2+677*x+849 := by
  let e:=eval₂RingHom f x
  change e ((X:(ZMod 1031)[X])^3-coefficientPoly i38ResidueCubicTail)=_
  rw [map_sub,map_pow,coefficientPoly,map_sum,Fin.sum_univ_three]
  have a₀ : i38ResidueCubicTail 0=-(849:ZMod 1031) := rfl
  have a₁ : i38ResidueCubicTail 1=-(677:ZMod 1031) := rfl
  have a₂ : i38ResidueCubicTail 2=-(798:ZMod 1031) := rfl
  simp only [map_mul,map_pow,e,coe_eval₂RingHom,eval₂_C,eval₂_X,a₀,a₁,a₂,map_neg,
    map_ofNat,show (0:Fin 3).val=0 from rfl,show (1:Fin 3).val=1 from rfl,
    show (2:Fin 3).val=2 from rfl,pow_zero,pow_one,mul_one]
  ring

theorem i38_cubic_model_root (a : S) (hp : (1031:S)=0)
    (root : centerOneCubic (559:S) a=0) :
    (MonicCoefficientModel.modulus i38ResidueCubicTail).eval₂ (i38ResidueBaseHom hp) ((1470:S)*a)=0 := by
  let x:=(1470:S)*a
  have h:=center_one_i38_scaled_monic_root a hp root
  change IntegerPolyRootReplay.eval [849,677,798,1] x=0 at h
  simp only [IntegerPolyRootReplay.eval,Int.cast_ofNat,Int.cast_one,mul_zero,add_zero] at h
  rw [i38_cubic_monic_read]
  change x^3+798*x^2+677*x+849=0
  linear_combination h

noncomputable def i38CubicMap (a : S) (hp : (1031:S)=0)
    (root : centerOneCubic (559:S) a=0) : I38ResidueCubic→+*S :=
  MonicCoefficientModel.lift (i38ResidueBaseHom hp) ((1470:S)*a) (i38_cubic_model_root a hp root)

theorem i38_cubic_map_generator (a : S) (hp : (1031:S)=0)
    (root : centerOneCubic (559:S) a=0) :
    i38CubicMap a hp root i38CubicGenerator=(1470:S)*a :=
  MonicCoefficientModel.lift_generator _ _ _

theorem i38_cubic_map_a (a : S) (hp : (1031:S)=0)
    (root : centerOneCubic (559:S) a=0) :
    i38CubicMap a hp root i38CubicA=a := by
  rw [i38CubicA,map_mul,map_ofNat,i38_cubic_map_generator]
  have i : (876:S)*1470=1 := by linear_combination (1249:S)*hp
  rw [←mul_assoc,i,one_mul]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
