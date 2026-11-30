module
public import SDIRKSevenSingularUnitProgram
public import SDIRKSevenSingularSpectralActual
public import SDIRKSevenSingularSquareMap
public import SDIRKSevenMonicTower
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch.FiniteFreeResidueLift TowerVector Polynomial
open MonicQuotient (Q root ev red)

noncomputable section
set_option linter.style.haveILetI false
set_option maxHeartbeats 900000

local instance {R : Type*} [CommRing R] : Arithmetic R := ringArith R
local instance : Arithmetic Int := coeffIntArith
local instance : Arithmetic GhostV := ghostVArith

def singularKappaInt : ℤ[X] := X^2-polyList [1,2]

theorem singularKappaInt_monic : singularKappaInt.Monic := by
  apply monic_X_pow_sub
  apply lt_of_le_of_lt degree_le_natDegree
  exact_mod_cast (polyList_degree ([1,2]:List Int)).trans_lt (by decide : 1<2)

theorem singularKappaInt_degree : singularKappaInt.natDegree=2 := by
  unfold singularKappaInt
  rw [natDegree_sub_eq_left_of_natDegree_lt,natDegree_X_pow]
  rw [natDegree_X_pow]
  exact (polyList_degree ([1,2]:List Int)).trans_lt (by decide)

theorem singular_prime_gt_one (front : Bool) : 1<singularPrime front := by cases front <;> decide
local instance (front : Bool) : Fact (1<singularPrime front) := ⟨singular_prime_gt_one front⟩

abbrev SBase (front : Bool) := ZMod (singularPrime front)
abbrev SBottom := Q singularKappaInt
abbrev SRed0 (front : Bool) := Int.castRingHom (SBase front)
abbrev SBottomR (front : Bool) := Q (singularKappaInt.map (SRed0 front))
abbrev SBottomRed (front : Bool) := red singularKappaInt (SRed0 front)

def singularYPoly {R : Type*} [CommRing R] (front : Bool) (u : R) : R[X] :=
  X^30-polyList (scaledSide (singularScaleInt front:R)
    ((singularDegree30Low front).map (fun a=>horner u (a.take 2))))

theorem singularYPoly_monic {R : Type*} [CommRing R] (front : Bool) (u : R) :
    (singularYPoly front u).Monic := by
  apply monic_X_pow_sub
  apply lt_of_le_of_lt degree_le_natDegree
  have h := polyList_degree (scaledSide (singularScaleInt front:R)
    ((singularDegree30Low front).map (fun a=>horner u (a.take 2))))
  rw [scaledSide_length,List.length_map,singularDegree30Low_length] at h
  exact_mod_cast h.trans_lt (by decide : 30-1<30)

theorem singularYPoly_degree {R : Type*} [CommRing R] [Nontrivial R] (front : Bool) (u : R) :
    (singularYPoly front u).natDegree=30 := by
  unfold singularYPoly
  rw [natDegree_sub_eq_left_of_natDegree_lt,natDegree_X_pow]
  rw [natDegree_X_pow]
  apply (polyList_degree _).trans_lt
  rw [scaledSide_length,List.length_map,singularDegree30Low_length]
  decide

abbrev SP (front : Bool) := singularYPoly front (root singularKappaInt)
abbrev SPbar (front : Bool) := (SP front).map (SBottomRed front)
abbrev STop (front : Bool) := Q (SP front)
abbrev STopR (front : Bool) := Q (SPbar front)
abbrev STopRed (front : Bool) := MonicTower.upperRed singularKappaInt (SP front) (SRed0 front)
abbrev STopBaseUp (front : Bool) := algebraMap (SBottomR front) (STopR front)

theorem spectralHorner_read {K : Type*} [Field K] [CharZero K] {z u : K}
    (h : RKResearch.Certified.Graded.SDIRKSeven.Border.arithmeticKappa u=0) (a : List (List Int)) :
    singularZRead u z h a=singularHorner z u a := by
  change coeffEval (ghostVRead u h).f z (a.map ghostVLoad)=_
  induction a with
  | nil => simp [coeffEval,singularHorner,bihorner]
  | cons c a ih =>
    change ure (fun n:Int=>(n:K)) u (c.take 2)+z*coeffEval (ghostVRead u h).f z (a.map ghostVLoad)=
      horner u (c.take 2)+z*singularHorner z u a
    rw [ure_horner,ih]

theorem singularHorner_unfold {R : Type*} [CommRing R] (z u : R) (a : List (List Int)) :
    singularHorner z u a=ure id z (a.map (fun c=>horner u (c.take 2))) := by
  induction a with
  | nil => simp [singularHorner,bihorner,ure]
  | cons c a ih =>
    change horner u (c.take 2)+z*singularHorner z u a=_
    simp only [List.map_cons,ure_cons,id_eq,ih]

theorem singularZPolynomial_eval {R K : Type*} [CommRing R] [CommRing K]
    (ρ : R→+*K) (front : Bool) (u : R) (z : K) :
    (singularYPoly front u).eval₂ ρ ((singularScaleInt front:K)*z)=
      (singularScaleInt front:K)^29*singularHorner z (ρ u) (singularDegree30Data front) := by
  let l : K := singularScaleInt front
  let low := singularDegree30Low front
  let a := low.map (fun c=>horner (ρ u) (c.take 2))
  have ha : a.length=30 := by simp [a,low,singularDegree30Low_length]
  have hh : (scaledSide (singularScaleInt front:R)
         (low.map (fun c=>horner u (c.take 2)))).map ρ=scaledSide l a := by
    have pp := scaledSide_map (ringProgram ρ) (singularScaleInt front:R)
      (low.map (fun c=>horner u (c.take 2)))
    change (scaledSide (singularScaleInt front:R)
        (low.map (fun c=>horner u (c.take 2)))).map ρ=
      scaledSide (ρ (singularScaleInt front:R)) ((low.map (fun c=>horner u (c.take 2))).map ρ) at pp
    rw [pp,map_intCast,List.map_map]
    apply congrArg (scaledSide l)
    apply List.map_congr_left
    intro c _
    exact (ringProgram ρ).horner_map u (c.take 2)
  rw [singularYPoly,eval₂_sub,eval₂_X_pow,polyList_eval]
  change (l*z)^30-ure ρ (l*z) (scaledSide (singularScaleInt front:R)
      (low.map (fun c=>horner u (c.take 2))))=_
  have ee (ls : List R) : ure ρ (l*z) ls=ure id (l*z) (ls.map ρ) := by
    simpa only [id_eq] using (ure_map_comp ρ id (l*z) ls).symm
  rw [ee,hh,ure_native_scaled,ha,
    singularHorner_unfold,singularDegree30Data_split,List.map_append]
  change (l*z)^30- -(l^29*ure id z a)=l^29*ure id z (a++[horner (ρ u) [singularScaleInt front,0]])
  rw [show ure id z (a++[horner (ρ u) [singularScaleInt front,0]])=
    ure id z a+z^a.length*l from by
      change coeffEval id z (a++[horner (ρ u) [singularScaleInt front,0]])=_
      rw [coeffEval_append_shift]
      norm_num [coeffEval,ure,horner,l,native_num]]
  rw [ha]
  ring

variable {K : Type*} [Field K] [CharZero K]

def singularKappaEv (u : K) (h : RKResearch.Certified.Graded.SDIRKSeven.Border.arithmeticKappa u=0) :
    SBottom→+*K :=
  ev singularKappaInt (Int.castRingHom K) u (by
    rw [singularKappaInt,eval₂_sub,eval₂_X_pow,polyList_eval]
    norm_num [ure]
    unfold RKResearch.Certified.Graded.SDIRKSeven.Border.arithmeticKappa at h
    linear_combination -h)

theorem singularKappaEv_root (u : K)
    (h : RKResearch.Certified.Graded.SDIRKSeven.Border.arithmeticKappa u=0) :
    singularKappaEv u h (root singularKappaInt)=u := by unfold singularKappaEv; rw [MonicQuotient.ev_root]

theorem singularYRoot {u z : K}
    (hu : RKResearch.Certified.Graded.SDIRKSeven.Border.arithmeticKappa u=0)
    (front : Bool) (hf : singularZRead u z hu (singularDegree30Data front)=0) :
    (SP front).eval₂ (singularKappaEv u hu) ((singularScaleInt front:K)*z)=0 := by
  rw [singularZPolynomial_eval,singularKappaEv_root,←spectralHorner_read hu,hf,mul_zero]

def singularTopEv {u z : K}
    (hu : RKResearch.Certified.Graded.SDIRKSeven.Border.arithmeticKappa u=0)
    (front : Bool) (hf : singularZRead u z hu (singularDegree30Data front)=0) :
    STop front→+*K :=
  ev (SP front) (singularKappaEv u hu) _ (singularYRoot hu front hf)

theorem singularRank60_detect {u z : K}
    (hu : RKResearch.Certified.Graded.SDIRKSeven.Border.arithmeticKappa u=0)
    (front : Bool) (hf : singularZRead u z hu (singularDegree30Data front)=0)
    (c : STop front) (h : IsUnit (STopRed front c)) :
    singularTopEv hu front hf c≠0 := by
  apply MonicTower.detect singularKappaInt_monic (by rw [singularKappaInt_degree]; decide)
    (singularYPoly_monic front _) ZMod.intCast_surjective (Int.castRingHom K)
    Int.cast_injective u _ _ _ c h

#print axioms singularZPolynomial_eval
#print axioms singularRank60_detect
end
end RKResearch.Certified.MixedResidue.AAFour
end
