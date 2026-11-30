module
public import SDIRKSevenAABlockedHorner
public import SDIRKSevenMonicQuotient
public import SDIRKSevenTowerVectorSound
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open Polynomial
open RKResearch.FiniteFreeResidueLift
open RKResearch.Certified.CoefficientResultant
open TowerVector (ure read_fill vectorRead)

noncomputable section
set_option maxRecDepth 4096
set_option linter.style.haveILetI false

abbrev Mod101 := ZMod 101
abbrev ZTo101 : ℤ→+*Mod101 := Int.castRingHom Mod101
abbrev bar101 (f : ℤ[X]) : Mod101[X] := f.map ZTo101

local instance : Arithmetic Nat := mod101Scalar
local instance {R : Type*} [CommRing R] : Arithmetic R := ringArith R

variable {R : Type*} [CommRing R]

theorem mod101_nat_cast (φ : Mod101→+*R) (n : Nat) : ((n%101:Nat):R)=(n:R) := by
  simpa only [map_natCast] using congrArg φ (ZMod.natCast_mod n 101)

def mod101ScalarMap (φ : Mod101→+*R) : @ProgramMap Nat R mod101Scalar (ringArith R) where
  f := fun n=>(n:R)
  int := cast_fromInt φ (by decide : 0<101)
  add := fun a b=>(mod101_nat_cast φ (a+b)).trans (Nat.cast_add a b)
  mul := fun a b=>(mod101_nat_cast φ (a*b)).trans (Nat.cast_mul a b)
  neg := fun a=>(cast_fromInt φ (by decide : 0<101) (-(Int.ofNat a))).trans (by simp)
  inv := fun _=>Nat.cast_zero

def res101Modulus (a : Spectral101Entry) : Mod101[X] :=
  X^a.width-polyList ((a.low.take a.width).map (fun n:Nat=>(n:Mod101)))

theorem res101Modulus_monic (a : Spectral101Entry) : (res101Modulus a).Monic := by
  apply monic_X_pow_sub
  apply lt_of_le_of_lt degree_le_natDegree
  have h := polyList_degree ((a.low.take a.width).map (fun n:Nat=>(n:Mod101)))
  rw [List.length_map,List.length_take] at h
  have b : 0<a.width := by simp [Spectral101Entry.width]
  have m := Nat.min_le_left a.width a.low.length
  exact_mod_cast h.trans_lt (by omega)

theorem res101Modulus_degree (a : Spectral101Entry) : (res101Modulus a).natDegree=a.width := by
  haveI : Fact (1 < (101:Nat)) := ⟨by decide⟩
  rw [res101Modulus,natDegree_sub_eq_left_of_natDegree_lt,natDegree_X_pow]
  rw [natDegree_X_pow]
  have h := polyList_degree ((a.low.take a.width).map (fun n:Nat=>(n:Mod101)))
  rw [List.length_map,List.length_take] at h
  have b : 0<a.width := by simp [Spectral101Entry.width]
  have m := Nat.min_le_left a.width a.low.length
  exact h.trans_lt (by omega)

abbrev Res101 (a : Spectral101Entry) := MonicQuotient.Q (res101Modulus a)
abbrev root101 (a : Spectral101Entry) : Res101 a := MonicQuotient.root (res101Modulus a)

theorem res101Rel_read (a : Spectral101Entry) :
    ure (fun n:Nat=>(n:Res101 a)) (root101 a) (res101Rel a).val=(root101 a)^a.width := by
  have h := MonicQuotient.eval₂_root (res101Modulus a) (res101Modulus a)
  rw [MonicQuotient.mk_self] at h
  change ((X^a.width-polyList ((a.low.take a.width).map (fun n:Nat=>(n:Mod101))):Mod101[X])).eval₂
    (algebraMap Mod101 (Res101 a)) (root101 a)=0 at h
  rw [eval₂_sub,eval₂_X_pow,polyList_eval,ure_map_comp] at h
  simp only [map_natCast] at h
  exact (sub_eq_zero.mp h).symm

def res101Read (a : Spectral101Entry) :
    @ProgramMap (Spectral101V a) (Res101 a) (res101Ops a) (ringArith (Res101 a)) :=
  vectorRead (mod101ScalarMap (algebraMap Mod101 (Res101 a))) (root101 a) (·==0) (by
    intro v h
    change (v:Res101 a)=0
    rw [show v=0 from beq_iff_eq.mp h,Nat.cast_zero]) (res101Rel a) (res101Rel_read a)

abbrev res101ReadVal (a : Spectral101Entry) : Spectral101V a→Res101 a :=
  @ProgramMap.f _ _ (res101Ops a) (ringArith (Res101 a)) (res101Read a)

theorem res101Read_root (a : Spectral101Entry) : res101ReadVal a (res101S a)=root101 a := by
  unfold res101S
  split
  · rename_i h
    have r := res101Rel_read a
    rw [h,pow_one] at r
    exact r
  · change ure (fun n : Nat=>(n:Res101 a)) (root101 a) [0,1]=root101 a
    simp [ure]

theorem res101EvalInt (a : Spectral101Entry) (p : ℤ[X]) :
    p.eval₂ (Int.castRingHom (Res101 a)) (root101 a)=MonicQuotient.mk (res101Modulus a) (bar101 p) := by
  rw [←MonicQuotient.eval₂_root,eval₂_map]
  congr 1

theorem res101Poly_eval (φ : Mod101→+*R) (x : R) (a : Spectral101Entry) :
    (res101Modulus a).eval₂ φ x=res101Poly x a := by
  rw [res101Modulus,eval₂_sub,eval₂_X_pow,polyList_eval,ure_map_comp,res101Poly,native_pow,packetPoly_eval]
  simp only [map_natCast,subR,sub_eq_add_neg]

theorem maskPoly_eval (x : R) : aaJointStrip.eval₂ (Int.castRingHom R) x=maskPoly x := by
  simp only [aaJointStrip,maskPoly,native_pow,native_num,Nat.cast_ofNat,Nat.cast_one,subR,sub_eq_add_neg,
    eval₂_pow,eval₂_mul,eval₂_X,eval₂_add,eval₂_neg,eval₂_one,eval₂_ofNat]

def res101Product (p : List Spectral101Entry) : Mod101[X] :=
  (p.map res101Modulus).prod

theorem res101Product_eval (φ : Mod101→+*R) (x : R) (p : List Spectral101Entry) :
    (res101Product p).eval₂ φ x=res101Prefix x p := by
  induction p with
  | nil => simp [res101Product,res101Prefix]
  | cons b p ih =>
    change (res101Modulus b*res101Product p).eval₂ φ x=res101Poly x b*res101Prefix x p
    rw [eval₂_mul,res101Poly_eval,ih]

theorem res101Zeros_sound (a : Spectral101Entry) (v : Spectral101V a)
    (h : res101Zero a v=true) : res101ReadVal a v=0 := by
  change ure (fun n:Nat=>(n:Res101 a)) (root101 a) v.val=0
  exact coeffEval_of_zero _ _ _ _ h (fun c hc=>by rw [beq_iff_eq.mp hc,Nat.cast_zero])

theorem res101One_sound (a : Spectral101Entry) (v : Spectral101V a)
    (h : res101EqualOne a v=true) : res101ReadVal a v=1 := by
  have e := congrArg (ure (fun n:Nat=>(n:Res101 a)) (root101 a)) (beq_iff_eq.mp h)
  rw [read_fill _ (by change ((0:Nat):Res101 a)=0; simp),
    read_fill _ (by change ((0:Nat):Res101 a)=0; simp)] at e
  change res101ReadVal a v=ure (fun n:Nat=>(n:Res101 a)) (root101 a) [1] at e
  simpa [ure] using e

theorem res101F_read (a : Spectral101Entry) : res101ReadVal a (res101F a)=
    evalCoeffs (n:=30) (fun j=>MonicQuotient.mk (res101Modulus a) (bar101 (primaryInZ j)))
      (res101ReadVal a (res101Z a)) := by
  letI : Arithmetic (Spectral101V a) := res101Ops a
  have e := blockedTape_cached_map (res101Read a) primaryFCoeffs 30 4 (res101S a) (res101Z a)
  change res101ReadVal a (res101F a)=blockedTape primaryFCoeffs 30 4
    (res101ReadVal a (res101S a)) (res101ReadVal a (res101Z a))
    (powersWithNext (res101ReadVal a (res101Z a)) (numR 1) 10) at e
  rw [e,res101Read_root,blockedTape_eval _ 30 4 _ _ (by decide)]
  unfold primaryInZ
  simp_rw [res101EvalInt]

theorem res101H_read (a : Spectral101Entry) : res101ReadVal a (res101H a)=
    evalCoeffs (n:=92) (fun j=>MonicQuotient.mk (res101Modulus a) (bar101 (secondaryInZ j)))
      (res101ReadVal a (res101Z a)) := by
  letI : Arithmetic (Spectral101V a) := res101Ops a
  have e := blockedTape_cached_map (res101Read a) secondaryHCoeffs 92 10 (res101S a) (res101Z a)
  change res101ReadVal a (res101H a)=blockedTape secondaryHCoeffs 92 10
    (res101ReadVal a (res101S a)) (res101ReadVal a (res101Z a))
    (powersWithNext (res101ReadVal a (res101Z a)) (numR 1) 10) at e
  rw [e,res101Read_root,blockedTape_eval _ 92 10 _ _ (by decide)]
  unfold secondaryInZ
  simp_rw [res101EvalInt]

theorem res101Mask_read (prev : List Spectral101Entry) (a : Spectral101Entry) (h : res101UnitChecks prev a=true) :
    IsUnit (MonicQuotient.mk (res101Modulus a) (bar101 aaJointStrip)) := by
  letI : Arithmetic (Spectral101V a) := res101Ops a
  have hM : res101EqualOne a (maskPoly (res101S a)*res101InverseMask a)=true := by
    simp only [res101UnitChecks,Bool.and_eq_true] at h
    exact h.1
  have e := res101One_sound a _ hM
  have mul : res101ReadVal a (maskPoly (res101S a)*res101InverseMask a)=
      res101ReadVal a (maskPoly (res101S a))*res101ReadVal a (res101InverseMask a) := (res101Read a).mul _ _
  have rd : res101ReadVal a (maskPoly (res101S a))=maskPoly (res101ReadVal a (res101S a)) := maskPoly_map (res101Read a) _
  rw [mul,rd,res101Read_root,←maskPoly_eval,res101EvalInt] at e
  exact isUnit_iff_exists_inv.mpr ⟨_,e⟩

theorem res101Prefix_read (prev : List Spectral101Entry) (a : Spectral101Entry)
    (h : res101UnitChecks prev a=true) : IsUnit (MonicQuotient.mk (res101Modulus a) (res101Product prev)) := by
  letI : Arithmetic (Spectral101V a) := res101Ops a
  have hP : res101EqualOne a (res101Prefix (res101S a) prev*res101InversePrefix a)=true := by
    simp only [res101UnitChecks,Bool.and_eq_true] at h
    exact h.2
  have e := res101One_sound a _ hP
  have mul : res101ReadVal a (res101Prefix (res101S a) prev*res101InversePrefix a)=
      res101ReadVal a (res101Prefix (res101S a) prev)*res101ReadVal a (res101InversePrefix a) := (res101Read a).mul _ _
  have rd : res101ReadVal a (res101Prefix (res101S a) prev)=res101Prefix (res101ReadVal a (res101S a)) prev :=
    res101Prefix_map (res101Read a) _ _
  rw [mul,rd,res101Read_root,←res101Product_eval (algebraMap Mod101 (Res101 a)),MonicQuotient.eval₂_root] at e
  exact isUnit_iff_exists_inv.mpr ⟨_,e⟩

#print axioms res101F_read
#print axioms res101H_read
#print axioms res101Prefix_read

end
end RKResearch.Certified.MixedResidue.AAFour
end
