module
public import SDIRKSevenAAPowerJetProgram
public import SDIRKSevenAAJetSound
public import SDIRKSevenReverseSylvester
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open Polynomial Module
open RKResearch.FiniteFreeResidueLift
open RKResearch.Certified.CoefficientResultant
open TowerVector (ure ure_cons)
open scoped BigOperators

noncomputable section
set_option linter.style.haveILetI false

local instance (d : Nat) : Arithmetic (JetVec d) := jetOps d
local instance {R : Type*} [CommRing R] : Arithmetic R := ringArith R

/-- An additional small monic quotient over the exact rational jet. -/
def powerPoly {d k : Nat} (rel : PowerVec d k) : (JetAlg (d+2))[X] :=
  X^(k+2)-polyList (rel.val.map (jetRead (d+1)).f)

theorem powerPoly_monic {d k : Nat} (rel : PowerVec d k) : (powerPoly rel).Monic := by
  apply monic_X_pow_sub
  apply lt_of_le_of_lt degree_le_natDegree
  have h := polyList_degree (rel.val.map (jetRead (d+1)).f)
  rw [List.length_map] at h
  exact_mod_cast h.trans_lt (by have := rel.property; omega)

theorem jetAlg_nontrivial (d : Nat) : Nontrivial (JetAlg (d+1)) := by
  haveI : Nonempty (Fin (d+1)) := ⟨⟨0,by omega⟩⟩
  have h := (MonicQuotient.basis (monic_X_pow (R:=ℚ) (d+1)) (natDegree_X_pow (R:=ℚ) (d+1))).equivFun
  exact h.symm.injective.nontrivial

theorem powerPoly_degree {d k : Nat} (rel : PowerVec d k) : (powerPoly rel).natDegree=k+2 := by
  haveI := jetAlg_nontrivial (d+1)
  rw [powerPoly,natDegree_sub_eq_left_of_natDegree_lt,natDegree_X_pow]
  rw [natDegree_X_pow]
  have h := polyList_degree (rel.val.map (jetRead (d+1)).f)
  rw [List.length_map] at h
  exact h.trans_lt (by have := rel.property; omega)

abbrev PowerAlg {d k : Nat} (rel : PowerVec d k) := MonicQuotient.Q (powerPoly rel)
abbrev powRoot {d k : Nat} (rel : PowerVec d k) : PowerAlg rel := MonicQuotient.root (powerPoly rel)
abbrev powIncl {d k : Nat} (rel : PowerVec d k) : JetAlg (d+2)→+*PowerAlg rel := algebraMap _ _

def powBasis {d k : Nat} (rel : PowerVec d k) : Basis (Fin (k+2)) (JetAlg (d+2)) (PowerAlg rel) := by
  haveI := jetAlg_nontrivial (d+1)
  exact MonicQuotient.basis (powerPoly_monic rel) (powerPoly_degree rel)

theorem powBasis_pow {d k : Nat} (rel : PowerVec d k) (i : Fin (k+2)) :
    powBasis rel i = (powRoot rel)^i.val := by
  haveI := jetAlg_nontrivial (d+1)
  exact MonicQuotient.basis_pow _ _ _

def jetPowerCast {d k : Nat} (rel : PowerVec d k) :
    @ProgramMap (JetVec (d+1)) (PowerAlg rel) (jetOps (d+1)) (ringArith (PowerAlg rel)) := by
  let g := jetRead (d+1)
  refine ⟨fun x=>powIncl rel (g.f x),?_,?_,?_,?_,?_⟩
  · intro n; rw [g.int,map_intCast]
  · intro a b; rw [g.add,map_add]
  · intro a b; rw [g.mul,map_mul]
  · intro a; rw [g.neg,map_neg]
  · intro a; rw [g.inv]
    exact map_zero _

theorem powerRead_relation {d k : Nat} (rel : PowerVec d k) :
    ure (jetPowerCast rel).f (powRoot rel) rel.val=(powRoot rel)^(k+2) := by
  have t := MonicQuotient.eval₂_root (powerPoly rel) (powerPoly rel)
  rw [MonicQuotient.mk_self] at t
  change ((X^(k+2)-polyList (rel.val.map (jetRead (d+1)).f)):(JetAlg (d+2))[X]).eval₂
    (powIncl rel) (powRoot rel)=0 at t
  rw [eval₂_sub,eval₂_X_pow,polyList_eval,ure_map_comp] at t
  exact (sub_eq_zero.mp t).symm

def powerRead {d k : Nat} (rel : PowerVec d k) :
    @ProgramMap (PowerVec d k) (PowerAlg rel) (powerOps rel) (ringArith (PowerAlg rel)) :=
  TowerVector.vectorRead (jetPowerCast rel) (powRoot rel) jetZero (by
    intro a h
    change powIncl rel ((jetRead (d+1)).f a)=0
    rw [jetRead_zero a h,map_zero]) rel (powerRead_relation rel)

abbrev powerEval {d k : Nat} (rel : PowerVec d k) : PowerVec d k→PowerAlg rel :=
  @ProgramMap.f _ _ (powerOps rel) (ringArith (PowerAlg rel)) (powerRead rel)

theorem powerRead_zero {d k : Nat} (rel a : PowerVec d k) (h : powerZero a=true) : (powerEval rel) a=0 := by
  change ure (jetPowerCast rel).f (powRoot rel) a.val=0
  apply coeffEval_of_zero _ _ _ _ h
  intro a h
  change powIncl rel ((jetRead (d+1)).f a)=0
  rw [jetRead_zero a h,map_zero]

theorem powerRead_const {d k : Nat} (rel : PowerVec d k) (a : JetVec (d+1)) :
    (powerEval rel) (TowerVector.gConst a)=powIncl rel ((jetRead (d+1)).f a) := by
  change ure (jetPowerCast rel).f (powRoot rel) [a]=_
  simp [ure,jetPowerCast]

@[simp] theorem powerRead_root {d k : Nat} (rel : PowerVec d k) :
    (powerEval rel) (TowerVector.gRoot k)=powRoot rel := by
  change ure (jetPowerCast rel).f (powRoot rel) [numR 0,numR 1]=_
  simp [ure,ProgramMap.num]

theorem ure_coeff_sum {C R : Type*} [CommRing R] (ρ : C→R) (zero : C) (hz : ρ zero=0)
    (x : R) (n : Nat) (p : List C) (h : p.length≤n) :
    ure ρ x p=∑ i : Fin n,ρ ((p[i.val]?).getD zero)*x^i.val := by
  induction n generalizing p with
  | zero =>
    have e : p=[] := List.length_eq_zero_iff.mp (by omega)
    simp [e,ure]
  | succ n ih =>
    cases p with
    | nil => simp [ure,hz]
    | cons a p =>
      rw [Fin.sum_univ_succ]
      change ρ a+x*ure ρ x p=ρ a*x^0+(∑ i : Fin n,ρ ((p[i.val]?).getD zero)*x^(i.val+1))
      simp only [pow_zero,mul_one,pow_succ,←mul_assoc,←Finset.sum_mul]
      rw [ih p (by simpa only [List.length_cons,Nat.succ_le_succ_iff] using h)]
      ring

theorem powerRead_repr {d k : Nat} (rel a : PowerVec d k) (j : Fin (k+2)) :
    (powBasis rel).repr ((powerEval rel) a) j = (jetRead (d+1)).f ((a.val[j.val]?).getD (numR 0)) := by
  classical
  let v : Fin (k+2)→JetAlg (d+2) := fun i=>(jetRead (d+1)).f ((a.val[i.val]?).getD (numR 0))
  have h : (powBasis rel).equivFun.symm v = (powerEval rel) a := by
    rw [Basis.equivFun_symm_apply]
    calc
      (∑ i : Fin (k+2),v i • powBasis rel i)=∑ i : Fin (k+2),powIncl rel (v i)*(powRoot rel)^i.val := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Algebra.smul_def (R:=JetAlg (d+2)) (A:=PowerAlg rel),powBasis_pow]
      _ = powerEval rel a := by
        change _=ure (jetPowerCast rel).f (powRoot rel) a.val
        rw [ure_coeff_sum (jetPowerCast rel).f (numR 0) (by rw [ProgramMap.num,native_num,Nat.cast_zero])
          _ (k+2) _ a.property]
        rfl
  have e := congrFun (congrArg (powBasis rel).equivFun h) j
  rw [LinearEquiv.apply_symm_apply] at e
  exact e.symm

theorem powerMul_read {d k : Nat} (rel a : PowerVec d k) (i j : Fin (k+2)) :
    (jetRead (d+1)).f (powerMulH rel a i.val j.val)=
      (powBasis rel).repr ((powRoot rel)^i.val*(powerEval rel) a) j := by
  letI : Arithmetic (PowerVec d k) := powerOps rel
  have e := (powerRead_repr rel ((TowerVector.gRoot k ⇈ i.val)*a) j).symm
  have m : powerEval rel ((TowerVector.gRoot k ⇈ i.val)*a)=
      powerEval rel (TowerVector.gRoot k ⇈ i.val)*powerEval rel a := (powerRead rel).mul _ _
  have p : powerEval rel (TowerVector.gRoot k ⇈ i.val)=
      powerEval rel (TowerVector.gRoot k) ⇈ i.val := (powerRead rel).power _ _
  rw [m,p,powerRead_root,native_pow] at e
  exact e

def orientCoeffs {R : Type*} {n : Nat} (rev : Bool) (p : Fin (n+1)→R) : Fin (n+1)→R :=
  if rev then fun i=>p i.rev else p

theorem powerTape_read {d k : Nat} (rel : PowerVec d k) (rev : Bool) (a : Int)
    (rows : List (List Int)) (n : Nat) :
    (powerEval rel) (powerTape rel rev a rows n)=
      evalCoeffs (fun j=>powIncl rel (orientCoeffs rev
        (fun j : Fin (n+1)=>jetShiftEval a (d+2) (readZColumn rows j.val)) j)) (powRoot rel) := by
  letI : Arithmetic (PowerVec d k) := powerOps rel
  have entries (j : Nat) : (powerEval rel) (TowerVector.gConst (horner (jetShift a d) (jetColumn rows j)))=
     powIncl rel (jetShiftEval a (d+2) (readZColumn rows j)) := by
    rw [powerRead_const,ProgramMap.horner_map,jetRead_shift]
    change powIncl rel (horner ((a:JetAlg (d+2))+jetRoot (d+2)) (jetColumn rows j))=
      powIncl rel ((readZColumn rows j).eval₂ (Int.castRingHom _) ((a:JetAlg (d+2))+jetRoot (d+2)))
    rw [readZColumn,polyList_eval]
    exact congrArg (powIncl rel) (ure_horner _ _).symm
  let co : Nat→PowerVec d k := fun j=>TowerVector.gConst
    (horner (jetShift a d) (jetColumn rows (if rev then j else n-j)))
  have m := reciprocalHorner_map (powerRead rel) co (TowerVector.gRoot k) n
  change powerEval rel (powerTape rel rev a rows n)=
    reciprocalHorner (fun j=>powerEval rel (co j)) (powerEval rel (TowerVector.gRoot k)) n at m
  rw [m,powerRead_root,reciprocalHorner_eq_eval]
  cases rev with
  | false =>
    simp only [co,Bool.false_eq_true,ite_false,orientCoeffs,entries]
    rw [←evalCoeffs_reverse_eq]
    congr 1
    funext j
    have eq : n-j.rev.val=j.val := by simp only [Fin.val_rev]; have := j.isLt; omega
    rw [eq]
  | true =>
    simp only [co,ite_true,orientCoeffs,entries]
    exact (evalCoeffs_reverse_eq (fun j : Fin (n+1)=>
      powIncl rel (jetShiftEval a (d+2) (readZColumn rows j.val))) (powRoot rel)).symm

#print axioms powerRead_relation
#print axioms powerMul_read
#print axioms powerTape_read

end
end RKResearch.Certified.MixedResidue.AAFour
end
