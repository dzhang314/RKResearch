module
public import SDIRKSevenAALeaderTower

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open Polynomial
open RKResearch.FiniteFreeResidueLift
open TowerVector (ure ure_cons vectorRead read_fill)

noncomputable section

local instance {B : Type*} [CommRing B] : Arithmetic B := ringArith B
local instance : Arithmetic Nat := leaderScalar
local instance : Arithmetic LBase := leaderBaseOps
local instance : Arithmetic LTop := leaderTopOps

variable {B : Type*} [CommRing B]

theorem scalarMod (φ : ZMod 13→+*B) (n : Nat) : ((n%13:Nat):B)=(n:B) := by
  simpa only [map_natCast] using congrArg φ (ZMod.natCast_mod n 13)

def leaderScalarMap (φ : ZMod 13→+*B) : @ProgramMap Nat B leaderScalar (ringArith B) where
  f := fun n => (n:B)
  int := cast_fromInt φ (by decide : 0<13)
  add := fun a b=>(scalarMod φ (a+b)).trans (Nat.cast_add a b)
  mul := fun a b=>(scalarMod φ (a*b)).trans (Nat.cast_mul a b)
  neg := fun a=> (cast_fromInt φ (by decide : 0<13) (-(Int.ofNat a))).trans (by simp)
  inv := fun _=>Nat.cast_zero

theorem leaderZ_rel_read (φ : ZMod 13→+*B) (z : B)
    (h : leaderZPoly.eval₂ (φ.comp rho) z=0) :
    ure (leaderScalarMap φ).f z zRelV.val=z^6 := by
  rw [leaderZPoly,eval₂_sub,eval₂_X_pow,polyList_eval] at h
  change ure (fun n:Nat=>(n:B)) z (leaderZLow.map (fromInt 13))=z^6
  rw [ure_map_comp]
  have q : (fun c:Int => ((fromInt 13 c:Nat):B))=(φ.comp rho : Int→B) := by
    funext c
    rw [cast_fromInt φ (by decide : 0<13)]
    change (c:B)=φ (c:ZMod 13)
    exact (map_intCast φ c).symm
  rw [q]
  exact (sub_eq_zero.mp h).symm

def leaderBaseReadAt (φ : ZMod 13→+*B) (z : B)
    (h : leaderZPoly.eval₂ (φ.comp rho) z=0) : @ProgramMap LBase B leaderBaseOps (ringArith B) :=
  vectorRead (leaderScalarMap φ) z (·==0) (by
    intro a ha
    change (a:B)=0
    rw [show a=0 from beq_iff_eq.mp ha,Nat.cast_zero]) zRelV (leaderZ_rel_read φ z h)

@[simp] theorem leaderBaseRead_Z (φ : ZMod 13→+*B) (z : B)
    (h : leaderZPoly.eval₂ (φ.comp rho) z=0) : (leaderBaseReadAt φ z h).f leaderZV=z := by
  change ure (fun n:Nat=>(n:B)) z [0,1]=z
  simp [ure,List.foldr]

theorem leaderBaseRead_zero (φ : ZMod 13→+*B) (z : B)
    (h : leaderZPoly.eval₂ (φ.comp rho) z=0) (a : LBase) (ha : baseZero a=true) :
    (leaderBaseReadAt φ z h).f a=0 := by
  change ure (fun n:Nat=>(n:B)) z a.val=0
  exact coeffEval_of_zero _ _ _ _ ha (fun n hn=>by rw [beq_iff_eq.mp hn,Nat.cast_zero])

abbrev leaderBaseMap0 : ZMod 13→+*LeaderBaseR := algebraMap _ _

def leaderBaseRead : @ProgramMap LBase LeaderBaseR leaderBaseOps (ringArith LeaderBaseR) :=
  leaderBaseReadAt leaderBaseMap0 leaderZR (by
    rw [←eval₂_map,MonicQuotient.eval₂_root,MonicQuotient.mk_self])

abbrev baseToTop : LeaderBase→+*LeaderTop := algebraMap _ _
abbrev baseToTopR : LeaderBaseR→+*LeaderTopR := algebraMap _ _

abbrev leaderZIntoR : LeaderTopR := baseToTopR leaderZR
abbrev leaderInnerMap : ZMod 13→+*LeaderTopR := baseToTopR.comp leaderBaseMap0

theorem leaderInnerEval : leaderZPoly.eval₂ (leaderInnerMap.comp rho) leaderZIntoR=0 := by
  change leaderZPoly.eval₂ (baseToTopR.comp (leaderBaseMap0.comp rho)) (baseToTopR leaderZR)=0
  rw [←hom_eval₂]
  rw [←eval₂_map,MonicQuotient.eval₂_root,MonicQuotient.mk_self,map_zero]

def leaderBaseReadTop : @ProgramMap LBase LeaderTopR leaderBaseOps (ringArith LeaderTopR) :=
  leaderBaseReadAt leaderInnerMap leaderZIntoR leaderInnerEval

theorem ure_map_hom {R S T : Type*} [CommRing S] [CommRing T] (f : R→S) (g : S→+*T)
    (z : S) (a : List R) : g (ure f z a)=ure (fun x=>g (f x)) (g z) a := by
  induction a with
  | nil => exact map_zero g
  | cons c a ih => rw [ure_cons,ure_cons,map_add,map_mul,ih]

theorem leaderBaseRead_top (a : LBase) : leaderBaseReadTop.f a=baseToTopR (leaderBaseRead.f a) := by
  change ure (fun n:Nat=>(n:LeaderTopR)) (baseToTopR leaderZR) a.val=
    baseToTopR (ure (fun n:Nat=>(n:LeaderBaseR)) leaderZR a.val)
  rw [ure_map_hom]
  simp only [map_natCast]

theorem leaderZ_top_read : leaderBaseReadTop.f leaderZV=leaderZIntoR :=
  leaderBaseRead_Z _ _ _

theorem leaderL_top_read : leaderBaseReadTop.f leaderLV=baseToTopR (leaderBaseRed leaderL) := by
  rw [leaderLV,ProgramMap.horner_map,leaderZ_top_read,leaderL]
  change _= (baseToTopR.comp leaderBaseRed) (horner leaderZ leaderFLead)
  rw [show (baseToTopR.comp leaderBaseRed) (horner leaderZ leaderFLead)=
       (ringProgram (baseToTopR.comp leaderBaseRed)).f (horner leaderZ leaderFLead) from rfl,
    ProgramMap.horner_map]
  simp only [ringProgram,RingHom.comp_apply,MonicQuotient.red_root]

theorem leaderH_top_read : (leaderFHead.map (horner leaderZV)).map leaderBaseReadTop.f=
    leaderH.map (baseToTopR.comp leaderBaseRed) := by
  simp only [leaderH,List.map_map]
  apply List.map_congr_left
  intro c _
  rw [Function.comp_apply,Function.comp_apply,ProgramMap.horner_map,leaderZ_top_read]
  change _=(ringProgram (baseToTopR.comp leaderBaseRed)).f (horner leaderZ c)
  rw [ProgramMap.horner_map]
  simp only [ringProgram,RingHom.comp_apply,MonicQuotient.red_root]

theorem leaderY_rel_read : ure leaderBaseReadTop.f leaderYR yRelV.val=leaderYR^9 := by
  have e : leaderYPoly.eval₂ (baseToTopR.comp leaderBaseRed) leaderYR=0 := by
    rw [←eval₂_map,MonicQuotient.eval₂_root,MonicQuotient.mk_self]
  change ((X^9-polyList (scaledSide leaderL leaderH)):LeaderBase[X]).eval₂
      (baseToTopR.comp leaderBaseRed) leaderYR=0 at e
  rw [eval₂_sub,eval₂_X_pow,polyList_eval] at e
  rw [sub_eq_zero.mp e]
  have t := scaledSide_map (ringProgram (baseToTopR.comp leaderBaseRed)) leaderL leaderH
  change (scaledSide leaderL leaderH).map (baseToTopR.comp leaderBaseRed)=
    scaledSide (baseToTopR (leaderBaseRed leaderL)) (leaderH.map (baseToTopR.comp leaderBaseRed)) at t
  change ure leaderBaseReadTop.f leaderYR (scaledSide leaderLV (leaderFHead.map (horner leaderZV)))=_
  rw [←show ure id leaderYR ((scaledSide leaderLV (leaderFHead.map (horner leaderZV))).map leaderBaseReadTop.f)
      =ure leaderBaseReadTop.f leaderYR (scaledSide leaderLV (leaderFHead.map (horner leaderZV))) by
        rw [ure_map_comp]; rfl,
    scaledSide_map leaderBaseReadTop,leaderL_top_read,leaderH_top_read,←t,ure_map_comp]; rfl

def leaderTopRead : @ProgramMap LTop LeaderTopR leaderTopOps (ringArith LeaderTopR) :=
  vectorRead leaderBaseReadTop leaderYR baseZero (leaderBaseRead_zero _ _ _) yRelV leaderY_rel_read

@[simp] theorem leaderTopRead_Y : leaderTopRead.f leaderYV=leaderYR := by
  change ure leaderBaseReadTop.f leaderYR [numR 0,numR 1]=leaderYR
  simp [ure,ProgramMap.num]

theorem leaderTop_const (a : LBase) : leaderTopRead.f (TowerVector.gConst a)=leaderBaseReadTop.f a := by
  change ure leaderBaseReadTop.f leaderYR [a]=leaderBaseReadTop.f a
  simp [ure]

@[simp] theorem leaderTopRead_Z : leaderTopRead.f leaderZTopV=leaderZIntoR :=
  (leaderTop_const leaderZV).trans leaderZ_top_read

theorem leaderBase_padded (a : LBase) :
    ure (fun n:Nat=>(n:LeaderBaseR)) leaderZR (TowerVector.fill a)=leaderBaseRead.f a :=
  read_fill _ (by change ((0:Nat):LeaderBaseR)=0; simp) _ _

theorem leaderTop_padded (a : LTop) :
    ure (ure (fun n:Nat=>(n:LeaderTopR)) leaderZIntoR) leaderYR (topFill a)=leaderTopRead.f a := by
  unfold topFill
  rw [ure_map_comp]
  have f : (fun b:LBase=>ure (fun n:Nat=>(n:LeaderTopR)) leaderZIntoR (TowerVector.fill b))=
      leaderBaseReadTop.f := by
    funext b
    exact read_fill _ (by change ((0:Nat):LeaderTopR)=0; simp) _ _
  rw [f]
  exact read_fill _ (by rw [ProgramMap.num,native_num,Nat.cast_zero]) _ _

theorem leaderBaseInverse_exact (h : leaderBaseCheck=true) :
    leaderBaseRead.f leaderLV*leaderBaseRead.f leaderLiV=1 := by
  have eq := congrArg (ure (fun n:Nat=>(n:LeaderBaseR)) leaderZR) (beq_iff_eq.mp h)
  simpa only [leaderBase_padded,ProgramMap.mul,ProgramMap.num,native_num,Nat.cast_one] using eq

theorem leaderTopInverse_exact (a inv : LTop) (h : (topFill (a*inv)==topFill (numR 1:LTop))=true) :
    leaderTopRead.f a*leaderTopRead.f inv=1 := by
  have eq := congrArg (ure (ure (fun n:Nat=>(n:LeaderTopR)) leaderZIntoR) leaderYR) (beq_iff_eq.mp h)
  simpa only [leaderTop_padded,ProgramMap.mul,ProgramMap.num,native_num,Nat.cast_one] using eq

theorem leaderL_unit_pair (h : leaderBaseCheck=true) :
    leaderRed (baseToTop leaderL)*leaderTopRead.f (TowerVector.gConst leaderLiV)=1 := by
  have e := congrArg baseToTopR (leaderBaseInverse_exact h)
  rw [leaderTop_const,leaderBaseRead_top]
  rw [map_mul,map_one] at e
  have t : leaderRed (baseToTop leaderL)=leaderBaseReadTop.f leaderLV := by
    rw [leaderL_top_read]
    exact MonicQuotient.red_algebraMap _ _ _
  simpa only [leaderBaseRead_top,t] using e

#print axioms leaderY_rel_read
#print axioms leaderTopInverse_exact
#print axioms leaderL_unit_pair

end
end RKResearch.Certified.MixedResidue.AAFour
end
