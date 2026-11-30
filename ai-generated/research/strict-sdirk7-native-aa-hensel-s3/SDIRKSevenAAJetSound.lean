module
public import SDIRKSevenAAJetProgram
public import SDIRKSevenAAJointProjection
public import SDIRKSevenReciprocalResultant
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open Polynomial
open TowerVector (ure)
open RKResearch.FiniteFreeResidueLift
open RKResearch.Certified.CoefficientResultant
open scoped BigOperators

noncomputable section

/-- The exact rational jet target, not an approximate Taylor model. -/
abbrev JetAlg (e : Nat) := MonicQuotient.Q ((X:ℚ[X])^e)
abbrev jetRoot (e : Nat) : JetAlg e := MonicQuotient.root ((X:ℚ[X])^e)

local instance (d : Nat) : Arithmetic (JetVec d) := jetOps d
local instance {R : Type*} [CommRing R] : Arithmetic R := ringArith R

def jetScalarMap (e : Nat) : @ProgramMap Rat (JetAlg e) jetRatArith (ringArith (JetAlg e)) :=
  ringProgram (algebraMap ℚ (JetAlg e))

theorem jetRoot_nilpotent (e : Nat) : (jetRoot e)^e=0 := by
  have h := MonicQuotient.eval₂_root ((X:ℚ[X])^e) ((X:ℚ[X])^e)
  rw [eval₂_X_pow,MonicQuotient.mk_self] at h
  exact h

def jetRead (d : Nat) : @ProgramMap (JetVec d) (JetAlg (d+1)) (jetOps d) (ringArith (JetAlg (d+1))) := by
  letI : Arithmetic Rat := jetRatArith
  refine TowerVector.vectorRead (jetScalarMap (d+1)) (jetRoot (d+1)) (·==0) ?_ (jetRel d) ?_
  · intro a ha
    have e : a=0 := beq_iff_eq.mp ha
    change algebraMap ℚ (JetAlg (d+1)) a=0
    rw [e,map_zero]
  · exact (jetRoot_nilpotent (d+1)).symm

@[simp] theorem jetRead_T (d : Nat) : (jetRead (d+1)).f (jetT d)=jetRoot (d+2) := by
  change ure (algebraMap ℚ _) (jetRoot (d+2)) [0,1]=jetRoot (d+2)
  simp [ure]

theorem jetRead_shift (a : Int) (d : Nat) :
    (jetRead (d+1)).f (jetShift a d)=(a:JetAlg (d+2))+jetRoot (d+2) := by
  rw [jetShift,ProgramMap.add,ProgramMap.int,jetRead_T]

theorem jetRead_zero {d : Nat} (a : JetVec d) (h : jetZero a=true) : (jetRead d).f a=0 := by
  change ure (algebraMap ℚ _) (jetRoot (d+1)) a.val=0
  exact coeffEval_of_zero _ _ _ _ h (fun n hn=>by rw [beq_iff_eq.mp hn,map_zero])

section Read
variable {A B : Type*} [Arithmetic A] [Arithmetic B]

theorem reciprocalHorner_map (g : ProgramMap A B) (a : Nat→A) (x : A) (n : Nat) :
    g.f (reciprocalHorner a x n)=reciprocalHorner (fun j=>g.f (a j)) (g.f x) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [reciprocalHorner,ProgramMap.add,ProgramMap.mul,ih,reciprocalHorner]

theorem reciprocalTape_map (g : ProgramMap A B) (rows : List (List Int)) (n : Nat) (s x : A) :
    g.f (reciprocalTape rows n s x)=reciprocalTape rows n (g.f s) (g.f x) := by
  unfold reciprocalTape
  rw [reciprocalHorner_map]
  congr 1
  funext j
  rw [ProgramMap.horner_map]

end Read

section Sound
variable {R : Type*} [CommRing R]

theorem reciprocalHorner_eq_eval (a : Nat→R) (x : R) (n : Nat) :
    reciprocalHorner a x n=reciprocalEval (fun i : Fin (n+1)=>a i.val) x := by
  induction n with
  | zero => simp [reciprocalHorner,reciprocalEval]
  | succ n ih =>
    rw [reciprocalHorner,ih]
    change a (n+1)+x*(∑ i : Fin (n+1),a i.val*x^(n-i.val))=
      ∑ i : Fin (n+1+1),a i.val*x^(n+1-i.val)
    rw [Fin.sum_univ_castSucc (fun i : Fin (n+1+1)=>a i.val*x^(n+1-i.val))]
    simp only [Fin.val_castSucc,Fin.val_last,Nat.sub_self,pow_zero,mul_one]
    rw [add_comm (a (n+1)),Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show n+1-i.val=(n-i.val)+1 by have := i.isLt; omega,pow_succ]
    ring

theorem reciprocalTape_eval (rows : List (List Int)) (n : Nat) (s x : R) :
    reciprocalTape rows n s x=reciprocalEval (fun j : Fin (n+1)=>
      (readZColumn rows j.val).eval₂ (Int.castRingHom R) s) x := by
  unfold reciprocalTape
  rw [reciprocalHorner_eq_eval]
  simp only [readZColumn,polyList_eval,jetColumn]
  congr 1
  funext j
  exact (ure_horner s _).symm

end Sound

/-- Literal shift of the spectral sum into the rational jet ring. -/
def jetShiftEval (a : Int) (e : Nat) : ℤ[X]→+*JetAlg e :=
  eval₂RingHom (Int.castRingHom (JetAlg e)) ((a:JetAlg e)+jetRoot e)

theorem jetShiftEval_poly (a : Int) (e : Nat) (p : ℤ[X]) :
    jetShiftEval a e p=MonicQuotient.mk ((X:ℚ[X])^e)
      ((p.map (Int.castRingHom ℚ)).comp (C (a:ℚ)+X)) := by
  rw [←MonicQuotient.eval₂_root,eval₂_comp,eval₂_add,eval₂_C,eval₂_X,eval₂_map]
  change p.eval₂ (Int.castRingHom _) ((a:JetAlg e)+jetRoot e)=
    p.eval₂ ((algebraMap ℚ (JetAlg e)).comp (Int.castRingHom ℚ))
      (algebraMap ℚ (JetAlg e) (a:ℚ)+jetRoot e)
  have cast : (algebraMap ℚ (JetAlg e)).comp (Int.castRingHom ℚ)=Int.castRingHom (JetAlg e) := by
    ext n
    change algebraMap ℚ (JetAlg e) (n:ℚ)=(n:JetAlg e)
    exact map_intCast _ _
  rw [cast,map_intCast]

/-- Vanishing at a rational jet implies an integral translated power factor.
Monicity transfers divisibility back to Z without a denominator check. -/
theorem translated_power_dvd_of_jet_zero (p : ℤ[X]) (a : Int) (e : Nat)
    (h : jetShiftEval a e p=0) : ((X:ℤ[X])-C a)^e∣p := by
  rw [jetShiftEval_poly] at h
  have jd : (X:ℚ[X])^e ∣ (p.map (Int.castRingHom ℚ)).comp (C (a:ℚ)+X) := by
    change MonicQuotient.mk ((X:ℚ[X])^e) _=MonicQuotient.mk _ 0 at h
    simpa only [sub_zero] using (MonicQuotient.mk_eq_mk _ _ _).mp h
  obtain ⟨q,hq⟩ := jd
  let p' := p.map (Int.castRingHom ℚ)
  let r : ℚ[X] := X-C (a:ℚ)
  have clean : ((C (a:ℚ)+X):ℚ[X]).comp r=X := by
    rw [add_comp,C_comp,X_comp]
    change C (a:ℚ)+(X-C (a:ℚ))=X
    ring
  have f : p'=r^e*q.comp r := by
    have h' := congrArg (fun f : ℚ[X]=>f.comp r) hq
    change (p'.comp (C (a:ℚ)+X)).comp r=(((X:ℚ[X])^e)*q).comp r at h'
    rwa [comp_assoc,clean,comp_X,mul_comp,pow_comp,X_comp] at h'
  apply (Polynomial.map_dvd_map (Int.castRingHom ℚ) Int.cast_injective ((monic_X_sub_C a).pow e)).mp
  rw [Polynomial.map_pow,Polynomial.map_sub,map_X,map_C]
  exact ⟨q.comp r,f⟩

/-- Abstract rank-one step. Two literal reciprocal tape zeros in the same
fixed-width jet yield divisibility of the original integral determinant. -/
theorem aa_translated_power_dvd_of_reciprocal_tapes (a : Int) (d : Nat) (r : JetVec (d+1))
    (f : jetZero (reciprocalTape primaryFCoeffs 30 (jetShift a d) r)=true)
    (h : jetZero (reciprocalTape secondaryHCoeffs 92 (jetShift a d) r)=true) :
    ((X:ℤ[X])-C a)^(d+2)∣aaJointResultant := by
  let g := jetRead (d+1)
  let ev := jetShiftEval a (d+2)
  let r' := g.f r
  have f0 := jetRead_zero _ f
  have h0 := jetRead_zero _ h
  change g.f (reciprocalTape primaryFCoeffs 30 (jetShift a d) r)=0 at f0
  change g.f (reciprocalTape secondaryHCoeffs 92 (jetShift a d) r)=0 at h0
  rw [reciprocalTape_map,jetRead_shift,reciprocalTape_eval] at f0 h0
  have q := fixedResultant_eq_zero_of_common_reciprocal
    (fun i=>ev (primaryInZ i)) (fun i=>ev (secondaryInZ i)) (by decide : 0<30+92) r' f0 h0
  rw [fixedResultant_map] at q
  exact translated_power_dvd_of_jet_zero aaJointResultant a (d+2) q

#print axioms translated_power_dvd_of_jet_zero
#print axioms aa_translated_power_dvd_of_reciprocal_tapes

end
end RKResearch.Certified.MixedResidue.AAFour
end
