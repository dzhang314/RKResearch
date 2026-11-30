module
public import SDIRKSevenAASpectral101Normalize
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open Polynomial
open TowerVector (ure ure_cons)

noncomputable section
set_option maxRecDepth 8192
local instance : Arithmetic Nat := mod101Scalar
local instance : Arithmetic Mod101[X] := ringArith _

/-- The packed coefficient list of the full monic modular projection.
The product certificate is sound for every coefficient, not just samples. -/
def res101PackedPoly (p : List Nat) : Mod101[X] := ure (fun n : Nat=>(n:Mod101[X])) X p

theorem packed_ure_eq_polyList (p : List Nat) : res101PackedPoly p=polyList (p.map fun c:Nat=>(c:Mod101)) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change (a:Mod101[X])+X*res101PackedPoly p=C (a:Mod101)+X*polyList (p.map fun c:Nat=>(c:Mod101))
    rw [map_natCast,ih]

theorem ure_neg_mod101 (p : List Nat) :
    ure (fun n : Nat=> ((fromInt 101 (-Int.ofNat n):Nat):Mod101[X])) X p = -res101PackedPoly p := by
  induction p with
  | nil => simp [ure,res101PackedPoly]
  | cons a p ih =>
    rw [ure_cons,cast_fromInt (C : Mod101→+*Mod101[X]) (by decide : 0<101),Int.cast_neg,Int.ofNat_eq_natCast,Int.cast_natCast,ih]
    change -(a:Mod101[X])+X*(-res101PackedPoly p)=-((a:Mod101[X])+X*res101PackedPoly p)
    ring

theorem res101Modulus_eq_packed (a : Spectral101Entry) (h : a.low.length=a.width) :
    res101PackedPoly (res101PolyList a)=res101Modulus a := by
  change ure (fun n:Nat=>(n:Mod101[X])) X
    (((a.low.take a.width).map (fun c=>fromInt 101 (-Int.ofNat c)))++[1])=_
  rw [ure_append,ure_map_comp,ure_neg_mod101,packed_ure_eq_polyList]
  unfold res101Modulus
  have e : ((a.low.take a.width).map (fun c=>fromInt 101 (-Int.ofNat c))).length=a.width := by
    rw [List.length_map,List.length_take,h,min_self]
  rw [e]
  simp [ure,sub_eq_add_neg,add_comm]

theorem res101Packed_mul (p q : List Nat) : res101PackedPoly (coeffProduct p q)=res101PackedPoly p*res101PackedPoly q := by
  letI : Arithmetic (List Nat) := listArith Nat
  let f := coeffListMap (mod101ScalarMap (C : Mod101→+*Mod101[X])) (X:Mod101[X])
  exact f.mul p q

theorem res101Packed_fold (p : List Spectral101Entry) (h : ∀ a∈p,a.low.length=a.width) :
    res101PackedPoly (p.foldr (fun a t=>coeffProduct (res101PolyList a) t) [1])=res101Product p := by
  induction p with
  | nil => simp [res101PackedPoly,ure,res101Product]
  | cons a p ih =>
    change res101PackedPoly (coeffProduct (res101PolyList a) (p.foldr _ [1]))=
      res101Modulus a*res101Product p
    rw [res101Packed_mul,res101Modulus_eq_packed a (h a (by simp)),ih (fun b hb=>h b (by simp [hb]))]

theorem spectral101_leaf_shapes : ∀ a∈spectral101Entries,a.low.length=a.width := by
  have check : spectral101Entries.all (fun a=>decide (a.low.length=a.width))=true := by decide
  intro a ha
  exact of_decide_eq_true (List.all_eq_true.mp check a ha)

theorem spectral101Packed_sound (cert : res101ListPassed=true) :
    spectral101Polynomial=res101PackedPoly spectral101Monic := by
  have c : (res101AllCoeffs==spectral101Monic)=true := cert
  have q : res101PackedPoly res101AllCoeffs=spectral101Polynomial :=
    res101Packed_fold spectral101Entries spectral101_leaf_shapes
  rw [beq_iff_eq.mp c] at q
  exact q.symm

#print axioms spectral101Packed_sound
end
end RKResearch.Certified.MixedResidue.AAFour
end
