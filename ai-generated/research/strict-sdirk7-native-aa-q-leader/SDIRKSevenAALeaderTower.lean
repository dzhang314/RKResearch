module
public import SDIRKSevenMonicTower
public import SDIRKSevenTowerVectorSound
public import SDIRKSevenAALeaderProgram
public import SDIRKSevenAAGenericSpectralIngress
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open Polynomial Module
open RKResearch.FiniteFreeResidueLift
open RKResearch.Certified.Graded.SDIRKSeven.Border
open TowerVector (ure ure_cons)

noncomputable section
set_option maxRecDepth 4096
set_option linter.style.haveILetI false

local instance {R : Type*} [CommRing R] : Arithmetic R := ringArith R

/-- The ascending list determines an honest polynomial at the exact layer. -/
def polyList {R : Type*} [CommRing R] (c : List R) : R[X] :=
  c.foldr (fun a p=>C a+X*p) 0

theorem polyList_degree {R : Type*} [CommRing R] (a : List R) :
    (polyList a).natDegree≤a.length-1 := by
  induction a with
  | nil => simp [polyList]
  | cons c a ih =>
    cases a with
    | nil => simp [polyList]
    | cons d as =>
      change (C c+X*polyList (d::as)).natDegree≤(c::d::as).length-1
      apply (natDegree_add_le _ _).trans (max_le _ _)
      · simp
      · have m : ((X:R[X])*polyList (d::as)).natDegree≤1+(polyList (d::as)).natDegree :=
          natDegree_mul_le.trans (Nat.add_le_add_right natDegree_X_le _)
        simp only [List.length_cons] at ih m ⊢
        omega

@[simp] theorem polyList_eval {R K : Type*} [CommRing R] [CommRing K] (ρ : R→+*K) (y : K)
    (a : List R) : (polyList a).eval₂ ρ y=ure ρ y a := by
  induction a with
  | nil => simp [polyList,ure]
  | cons c a ih =>
    change (C c+X*polyList a).eval₂ ρ y=ρ c+y*ure ρ y a
    rw [eval₂_add,eval₂_mul,eval₂_C,eval₂_X,ih]

@[simp] theorem native_num {R : Type*} [CommRing R] (n : Nat) : (numR n:R)=(n:R) := Int.cast_natCast n

@[simp] theorem native_pow {R : Type*} [CommRing R] (x : R) (n : Nat) : (x ⇈ n)=x^n := by
  induction n with
  | zero => simp [powR]
  | succ n ih => rw [powR,ih,pow_succ']

theorem leaderF_split : primaryFCoeffs=leaderFHead++[leaderFLead] := rfl

theorem leaderHead_length : leaderFHead.length=9 := rfl

theorem leaderZ_length : leaderZLow.length=6 := rfl

def leaderZPoly : ℤ[X] := X^6-polyList leaderZLow

theorem leaderZPoly_monic : leaderZPoly.Monic := by
  apply monic_X_pow_sub
  apply lt_of_le_of_lt degree_le_natDegree
  exact_mod_cast (polyList_degree leaderZLow).trans_lt (by rw [leaderZ_length]; decide)

theorem leaderZPoly_degree : leaderZPoly.natDegree=6 := by
  rw [leaderZPoly,natDegree_sub_eq_left_of_natDegree_lt,natDegree_X_pow]
  rw [natDegree_X_pow]
  exact (polyList_degree leaderZLow).trans_lt (by rw [leaderZ_length]; decide)

abbrev LeaderBase := MonicQuotient.Q leaderZPoly
abbrev LeaderBaseR := MonicQuotient.Q (leaderZPoly.map rho)

abbrev leaderBaseRed : LeaderBase→+*LeaderBaseR := MonicQuotient.red leaderZPoly rho

abbrev leaderZ : LeaderBase := MonicQuotient.root leaderZPoly
abbrev leaderZR : LeaderBaseR := MonicQuotient.root (leaderZPoly.map rho)

def leaderL : LeaderBase := horner leaderZ leaderFLead

def leaderH : List LeaderBase := leaderFHead.map (horner leaderZ)

def leaderYPoly : LeaderBase[X] := X^9-polyList (scaledSide leaderL leaderH)

theorem leaderYPoly_monic : leaderYPoly.Monic := by
  apply monic_X_pow_sub
  apply lt_of_le_of_lt degree_le_natDegree
  exact_mod_cast (polyList_degree (scaledSide leaderL leaderH)).trans_lt
    (by rw [scaledSide_length,leaderH,List.length_map,leaderHead_length]; decide)

abbrev LeaderTop := MonicQuotient.Q leaderYPoly
abbrev LeaderTopR := MonicQuotient.Q (leaderYPoly.map leaderBaseRed)

abbrev leaderRed : LeaderTop→+*LeaderTopR := MonicTower.upperRed leaderZPoly leaderYPoly rho
abbrev leaderY : LeaderTop := MonicQuotient.root leaderYPoly
abbrev leaderYR : LeaderTopR := MonicQuotient.root (leaderYPoly.map leaderBaseRed)

@[simp] theorem ure_map_comp {R T K : Type*} [CommRing K]
    (f : R→T) (g : T→K) (x : K) (a : List R) :
    ure g x (a.map f)=ure (fun c=>g (f c)) x a := by
  induction a with
  | nil => rfl
  | cons c a ih => simp only [List.map_cons,ure_cons,ih]

def ringProgram {R S : Type*} [CommRing R] [CommRing S] (f : R→+*S) :
    @ProgramMap R S (ringArith R) (ringArith S) :=
  ⟨f,map_intCast f,map_add f,map_mul f,map_neg f,fun _=>map_zero f⟩

theorem scaledSide_map {R S : Type*} [Arithmetic R] [Arithmetic S]
    (f : ProgramMap R S) (l : R) (a : List R) :
    (scaledSide l a).map f.f=scaledSide (f.f l) (a.map f.f) := by
  induction a with
  | nil => rfl
  | cons c a ih => simp [scaledSide,ProgramMap.neg,ProgramMap.mul,ih]

@[simp] theorem ure_horner {R : Type*} [CommRing R] (z : R) (a : List Int) :
    ure (fun c:Int=>(c:R)) z a=horner z a := by
  induction a with
  | nil => simp [ure,horner]
  | cons c a ih =>
    change (c:R)+z*ure (fun c:Int=>(c:R)) z a=(c:R)+z*horner z a
    rw [ih]

theorem ure_native_scaled {R : Type*} [CommRing R] (l s : R) (p : List R) :
    ure id (l*s) (scaledSide l p)= -(l^(p.length-1)*ure id s p) := by
  induction p with
  | nil => simp [scaledSide,ure]
  | cons a p ih =>
    cases p with
    | nil => simp [scaledSide,ure]
    | cons c p =>
      change -(a*(l ⇈ (c::p).length))+(l*s)*ure id (l*s) (scaledSide l (c::p))=
        -(l^((a::c::p).length-1)*(a+s*ure id s (c::p)))
      rw [native_pow,ih]
      simp only [List.length_cons,Nat.add_sub_cancel,pow_succ]
      ring

theorem ure_append {R K : Type*} [CommRing K] (f : R→K) (s : K) (a b : List R) :
    ure f s (a++b)=ure f s a+s^a.length*ure f s b := by
  induction a with
  | nil => simp [ure]
  | cons c a ih =>
    simp only [List.cons_append,ure_cons,List.length_cons,pow_succ,ih]
    ring

variable {K : Type*} [Field K] [CharZero K]

theorem leaderZPoly_exact (z : K) : leaderZPoly.eval₂ (Int.castRingHom K) z=aaQLeader z := by
  rw [leaderZPoly,eval₂_sub,eval₂_X_pow,polyList_eval,aaQLeader_exact]
  norm_num [leaderZLow,ure,List.foldr]
  ring

theorem leaderZ_root (z : K) (hz : aaQLeader z=0) :
    leaderZPoly.eval₂ (Int.castRingHom K) z=0 := (leaderZPoly_exact z).trans hz

def leaderBaseEv (z : K) (hz : aaQLeader z=0) : LeaderBase→+*K :=
  MonicQuotient.ev leaderZPoly (Int.castRingHom K) z (leaderZ_root z hz)

@[simp] theorem leaderBaseEv_Z (z : K) (hz : aaQLeader z=0) : leaderBaseEv z hz leaderZ=z :=
  MonicQuotient.ev_root _ _ _ _

omit [CharZero K] in
theorem coeffF_read_ure (z s : K) :
    ure (fun p=>horner z p) s primaryFCoeffs=aaProjectionF s z := by
  rw [←primaryF_read z s,coeffBivMap_apply]
  simp only [coeffEval,←ure_horner,ure]

theorem leaderY_eval (z s : K) (hz : aaQLeader z=0) :
    let e := leaderBaseEv z hz
    leaderYPoly.eval₂ e (e leaderL*s)= (e leaderL)^8*aaProjectionF s z := by
  let e := leaderBaseEv z hz
  change leaderYPoly.eval₂ e (e leaderL*s)=(e leaderL)^8*aaProjectionF s z
  rw [leaderYPoly,eval₂_sub,eval₂_X_pow,polyList_eval]
  have mapSide := scaledSide_map (ringProgram e) leaderL leaderH
  change (scaledSide leaderL leaderH).map e=scaledSide (e leaderL) (leaderH.map e) at mapSide
  have t : ure e (e leaderL*s) (scaledSide leaderL leaderH)=
      ure id (e leaderL*s) (scaledSide (e leaderL) (leaderH.map e)) := by
    rw [←mapSide,ure_map_comp]
    rfl
  rw [t,ure_native_scaled]
  have thisH : leaderH.map e=leaderFHead.map (horner z) := by
    unfold leaderH
    rw [List.map_map]
    apply List.map_congr_left
    intro p _
    have read := ProgramMap.horner_map (ringProgram e) leaderZ p
    change e (horner leaderZ p)=horner (e leaderZ) p at read
    rw [show e leaderZ=z from leaderBaseEv_Z z hz] at read
    exact read
  have thisL : e leaderL=horner z leaderFLead := by
    have read := ProgramMap.horner_map (ringProgram e) leaderZ leaderFLead
    change e leaderL=horner (e leaderZ) leaderFLead at read
    rw [show e leaderZ=z from leaderBaseEv_Z z hz] at read
    exact read
  have Fexp : aaProjectionF s z=ure (horner z) s leaderFHead+s^9*(e leaderL) := by
    rw [←coeffF_read_ure z s,leaderF_split,ure_append,leaderHead_length]
    simp [ure,thisL]
  have len : (leaderH.map e).length=9 := by rw [List.length_map,leaderH,List.length_map,leaderHead_length]
  rw [len,thisH,ure_map_comp,Fexp]
  simp only [id_eq]
  norm_num
  ring

theorem leaderY_root (z s : K) (hz : aaQLeader z=0) (hs : aaProjectionF s z=0) :
    leaderYPoly.eval₂ (leaderBaseEv z hz) ((leaderBaseEv z hz) leaderL*s)=0 := by
  rw [leaderY_eval z s hz,hs,mul_zero]

def leaderEv (z s : K) (hz : aaQLeader z=0) (hs : aaProjectionF s z=0) : LeaderTop→+*K :=
  MonicQuotient.ev leaderYPoly (leaderBaseEv z hz) (leaderBaseEv z hz leaderL*s) (leaderY_root z s hz hs)

theorem leaderUnitDetect (z s : K) (hz : aaQLeader z=0) (hs : aaProjectionF s z=0)
    (a : LeaderTop) (h : IsUnit (leaderRed a)) : leaderEv z s hz hs a≠0 := by
  letI : Fact (1 < (13:Nat)) := ⟨by decide⟩
  exact MonicTower.detect leaderZPoly_monic (by rw [leaderZPoly_degree]; decide) leaderYPoly_monic
    ZMod.intCast_surjective (Int.castRingHom K) Int.cast_injective z (leaderZ_root z hz)
    (leaderBaseEv z hz leaderL*s) (leaderY_root z s hz hs) a h

#print axioms leaderY_eval
#print axioms leaderUnitDetect

end
end RKResearch.Certified.MixedResidue.AAFour
end
