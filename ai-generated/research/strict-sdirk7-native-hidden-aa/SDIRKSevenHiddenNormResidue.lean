module
public import SDIRKSevenHiddenIntegerNorm
public import SDIRKSevenCoprimeResultantTransfer
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch.Certified.CoefficientResultant RKResearch.Certified.Graded.SDIRKSeven.Border
open Polynomial
open scoped BigOperators Polynomial

noncomputable section
set_option linter.style.haveILetI false
variable {K : Type*} [Field K] [CharZero K]
local instance : Arithmetic Int := coeffIntArith
local instance (A : Type*) [Arithmetic A] : Arithmetic (List A) := listArith A
local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

abbrev HiddenMod := ZMod 101
abbrev HiddenModPoly := Polynomial HiddenMod
local instance : Arithmetic HiddenModPoly := ringArith HiddenModPoly

def hiddenResiduePoly : ProgramMap (List Int) HiddenModPoly :=
  coeffListMap (coeffIntMap HiddenModPoly) X

theorem residueEmod101 (x : Int) : ((x%101:Int):HiddenMod)=(x:HiddenMod) := by
  have zero : ((101:Int):HiddenMod)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd 101 101).mpr (by norm_num)
  rw [Int.emod_def,Int.cast_sub,Int.cast_mul,zero,zero_mul,sub_zero]

theorem residueEmod101_poly (x : Int) : ((x%101:Int):HiddenModPoly)=(x:HiddenModPoly) := by
  rw [←map_intCast (C : HiddenMod→+*HiddenModPoly),←map_intCast (C : HiddenMod→+*HiddenModPoly)]
  rw [residueEmod101]

theorem hiddenResiduePoly_mod (p : List Int) : hiddenResiduePoly.f (p.map (·%101))=hiddenResiduePoly.f p := by
  change coeffEval (fun n : Int=>(n:HiddenModPoly)) X (p.map (·%101))=
    coeffEval (fun n : Int=>(n:HiddenModPoly)) X p
  rw [coeffEval_map_list]
  simp only [Function.comp_def,residueEmod101_poly]

theorem hiddenResiduePoly_ofFn (p : List Int) (n : Nat) (cap : p.length≤n) :
    hiddenResiduePoly.f p=Polynomial.ofFn n (fun i=>((p[i.val]?.getD 0:Int):HiddenMod)) := by
  change coeffEval (fun n : Int=>(n:HiddenModPoly)) X p=_
  rw [coeffEval_fin_getD _ 0 Int.cast_zero X p n cap,Polynomial.ofFn_eq_sum_monomial]
  apply Finset.sum_congr rfl
  intro i _
  rw [←C_mul_X_pow_eq_monomial,map_intCast]

section Generic
variable {A C : Type*} [Arithmetic A] [CommRing C]
local instance : Arithmetic C := ringArith C

theorem hiddenBezout_read (f : ProgramMap A C) (p q a b : A) :
    f.f (hiddenBezoutDifference p q a b)=f.f p*f.f a+f.f q*f.f b-1 := by
  simp only [hiddenBezoutDifference,subR,ProgramMap.add,ProgramMap.neg,ProgramMap.mul,
    ProgramMap.num,native_num,Nat.cast_one,sub_eq_add_neg]
end Generic

theorem hiddenResiduePoly_coprime (p q : List Int) (w : HiddenASpectralWitness)
    (h : (hiddenNormDifference (p.map (·%101)) (q.map (·%101)) w).all (fun x=>x%101==0)=true) :
    IsCoprime (hiddenResiduePoly.f p) (hiddenResiduePoly.f q) := by
  have hz := coeffEval_of_zero (fun n : Int=>(n:HiddenModPoly)) X _ _ h
    (fun n hn=>by
      rw [←residueEmod101_poly n,beq_iff_eq.mp hn,Int.cast_zero])
  change hiddenResiduePoly.f (hiddenBezoutDifference (p.map (·%101)) (q.map (·%101)) w.bezF w.bezG)=0 at hz
  rw [hiddenBezout_read,hiddenResiduePoly_mod,hiddenResiduePoly_mod] at hz
  refine ⟨hiddenResiduePoly.f w.bezF,hiddenResiduePoly.f w.bezG,?_⟩
  linear_combination hz

def hiddenNormCoeff (r : Bool) (p : List Int) (i : Fin (hiddenNormDegree r+1)) : Int :=
  (hiddenNormBody r p)[i.val]?.getD 0

theorem hiddenNormDegreeCaps (r : Bool) (p : List Int) :
    (hiddenNormBody r p).length≤hiddenNormDegree r+1 := List.length_take_le _ _

theorem hiddenNormEdges_paid (r : Bool) (p : List Int) (cb : hiddenNormEdges r p=true) :
    (p.take (hiddenNormShift r)).all (·==0)=true ∧
    (p.drop (hiddenNormShift r+hiddenNormDegree r+1)).all (·==0)=true ∧
    hiddenNormShift r≤p.length ∧
    (hiddenNormCoeff r p (Fin.last (hiddenNormDegree r)) : HiddenMod)≠0 := by
  simp only [hiddenNormEdges,Bool.and_eq_true,bne_iff_ne] at cb
  have nz := cb.2
  let s := hiddenNormShift r
  let d := hiddenNormDegree r
  have pS : s+d<p.length := by
    by_contra! h
    change (p[s+d]?.getD 0)%101≠0 at nz
    rw [List.getElem?_eq_none h] at nz
    exact nz rfl
  have hd : hiddenNormCoeff r p (Fin.last (hiddenNormDegree r)) =
      p[s+d]?.getD 0 := by
    unfold hiddenNormCoeff hiddenNormBody
    change (((p.drop s).take (d+1))[d]?.getD 0)=_
    rw [List.getElem?_take,List.getElem?_drop,ite_eq_left (Nat.lt_succ_self d)]
  have en : ((p[s+d]?.getD 0:Int):HiddenMod)≠0 := by
    intro z
    have m := ZMod.intCast_zmod_eq_zero_iff_dvd _ _ |>.mp z
    exact nz (Int.emod_eq_zero_of_dvd m)
  exact ⟨cb.1.1,cb.1.2,by omega,hd ▸ en⟩

theorem hiddenNorm_body_vanish (r : Bool) (p : List Int) (cb : hiddenNormEdges r p=true)
    (z : K) (hz : z≠0) (ev : coeffEval (fun n : Int=>(n:K)) z p=0) :
    evalCoeffs (fun i=> (hiddenNormCoeff r p i:K)) z=0 := by
  obtain ⟨p0,p1,pL,_⟩ := hiddenNormEdges_paid r p cb
  rw [coeffEval_eq_of_support p z _ (hiddenNormDegree r+1) p0
    (by simpa only [Nat.add_assoc] using p1) pL] at ev
  have hn := (mul_eq_zero.mp ev).resolve_left (pow_ne_zero _ hz)
  change coeffEval (fun n : Int=>(n:K)) z (hiddenNormBody r p)=0 at hn
  rw [coeffEval_fin_getD _ 0 Int.cast_zero _ _ _ (hiddenNormDegreeCaps r p)] at hn
  exact hn

theorem no_hidden_AA_spectral_contact (w : HiddenASpectralWitness)
    (receipt : hiddenASpectralPassed w=true) {z u v a c : K}
    (hu : pureThirdPolynomial u=0) (ha : pureFourthPolynomial u a=0)
    (nz : z≠0) (ct : ScalarCrossContacts z a c (arithmeticCoeffs u) (arithmeticCoeffs v)) : False := by
  let p := hiddenNormRaw false
  let q := hiddenNormRaw true
  change (hiddenSpectralVLengths && hiddenNormEdges false p && hiddenNormEdges true q &&
    (hiddenNormDifference ((hiddenNormBody false p).map (·%101))
      ((hiddenNormBody true q).map (·%101)) w).all (fun x=>x%101==0))=true at receipt
  simp only [Bool.and_eq_true] at receipt
  let α := 4*u
  let β := (α^2-8*α-8)*a
  obtain ⟨hα,hβ⟩ := hidden_actual_tower_relations hu ha
  change α^3-12*α^2+12*α+32=0 at hα
  change HiddenQuadratic α β at hβ
  have proj (r : Bool) := hiddenTapeProjection_vanish receipt.1.1.1 nz ct hα hβ r
  have pv := hiddenIntegerNorm_vanish α β z hα hβ false (proj false)
  have qv := hiddenIntegerNorm_vanish α β z hα hβ true (proj true)
  have ep := receipt.1.1.2
  have eq := receipt.1.2
  have zz := hiddenNorm_body_vanish false p ep z nz pv
  have ww := hiddenNorm_body_vanish true q eq z nz qv
  have cop := hiddenResiduePoly_coprime (hiddenNormBody false p) (hiddenNormBody true q) w receipt.2
  rw [hiddenResiduePoly_ofFn _ _ (hiddenNormDegreeCaps false p),
    hiddenResiduePoly_ofFn _ _ (hiddenNormDegreeCaps true q)] at cop
  let res : Int→+*HiddenMod := Int.castRingHom HiddenMod
  let emb : Int→+*K := Int.castRingHom K
  exact no_common_root_of_residue_coprime (hiddenNormCoeff false p) (hiddenNormCoeff true q)
    (by decide) (by decide) res emb Int.cast_injective
    (hiddenNormEdges_paid false p ep).2.2.2 (hiddenNormEdges_paid true q eq).2.2.2 cop z ⟨zz,ww⟩

#print axioms no_hidden_AA_spectral_contact
end
end RKResearch.Certified.MixedResidue.AAFour
end
