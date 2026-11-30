module
public import SDIRKSevenAASpectral101Program
public import SDIRKSevenAAJointProjection
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open Polynomial
open RKResearch.Certified.CoefficientResultant
open TowerVector (ure)
open scoped BigOperators

section Morphism
variable {A B : Type*} [Arithmetic A] [Arithmetic B]
attribute [local simp] ProgramMap.add ProgramMap.mul ProgramMap.neg

theorem powersWithNext_map (g : ProgramMap A B) (x a : A) (n : Nat) :
    ((powersWithNext x a n).1.map g.f,g.f (powersWithNext x a n).2)=powersWithNext (g.f x) (g.f a) n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have t := ih (a*x)
    rw [ProgramMap.mul] at t
    simp only [powersWithNext,List.map_cons]
    rw [←t]

theorem dotPowers_map (g : ProgramMap A B) (f : Nat→A) (j : Nat) (v : List A) :
    g.f (dotPowers f j v)=dotPowers (fun i=>g.f (f i)) j (v.map g.f) := by
  induction v generalizing j with
  | nil => simp [dotPowers]
  | cons a v ih => simp [dotPowers,ih]

theorem groupHorner_map (g : ProgramMap A B) (f : Nat→A) (p : List A) (z : A) (w j k : Nat) :
    g.f (groupHorner f p z w j k)=groupHorner (fun i=>g.f (f i)) (p.map g.f) (g.f z) w j k := by
  induction k generalizing j with
  | zero => simp [groupHorner]
  | succ k ih => simp [groupHorner,dotPowers_map,ih]

theorem blockedTape_map (g : ProgramMap A B) (rows : List (List Int)) (n k off : Nat)
    (s : A) (ps : List A) (step : A) :
    g.f (groupHorner (fun j=>if j≤n then horner s (jetColumn rows j) else numR 0) ps step 10 off k)=
      groupHorner (fun j=>if j≤n then horner (g.f s) (jetColumn rows j) else numR 0)
        (ps.map g.f) (g.f step) 10 off k := by
  rw [groupHorner_map]
  congr 1
  funext i
  split <;> simp_all

theorem blockedTape_cached_map (g : ProgramMap A B) (rows : List (List Int)) (n k : Nat) (s z : A) :
    g.f (blockedTape rows n k s z (powersWithNext z (numR 1) 10))=
      blockedTape rows n k (g.f s) (g.f z) (powersWithNext (g.f z) (numR 1) 10) := by
  have p := powersWithNext_map g z (numR 1) 10
  rw [ProgramMap.num] at p
  unfold blockedTape
  rw [groupHorner_map,show (powersWithNext z (numR 1) 10).1.map g.f =
    (powersWithNext (g.f z) (numR 1) 10).1 from congrArg Prod.fst p,
    show g.f (powersWithNext z (numR 1) 10).2=(powersWithNext (g.f z) (numR 1) 10).2 from congrArg Prod.snd p]
  congr 1
  funext i
  split <;> simp_all

theorem packetPoly_map (g : ProgramMap A B) (s : A) (a : List Nat) :
    g.f (packetPoly s a)=packetPoly (g.f s) a := by
  induction a with
  | nil => simp [packetPoly]
  | cons c a ih =>
    change g.f (numR c+s*packetPoly s a)=numR c+g.f s*packetPoly (g.f s) a
    rw [g.add,g.num,g.mul,ih]

theorem maskPoly_map (g : ProgramMap A B) (s : A) : g.f (maskPoly s)=maskPoly (g.f s) := by simp [maskPoly]

theorem res101Poly_map (g : ProgramMap A B) (s : A) (a : Spectral101Entry) :
    g.f (res101Poly s a)=res101Poly (g.f s) a := by simp [res101Poly,packetPoly_map]

theorem res101Prefix_map (g : ProgramMap A B) (s : A) (a : List Spectral101Entry) :
    g.f (res101Prefix s a)=res101Prefix (g.f s) a := by
  induction a with
  | nil => simp [res101Prefix]
  | cons b a ih =>
    change g.f (res101Poly s b*res101Prefix s a)=res101Poly (g.f s) b*res101Prefix (g.f s) a
    rw [g.mul,res101Poly_map,ih]

end Morphism

section Evaluation
variable {R : Type*} [CommRing R]
local instance : Arithmetic R := ringArith R

theorem powersWithNext_end (z a : R) (n : Nat) : (powersWithNext z a n).2=a*z^n := by
  induction n generalizing a with
  | zero => simp [powersWithNext]
  | succ n ih =>
    simp only [powersWithNext,ih,pow_succ]
    ring

theorem dotPowers_eval (f : Nat→R) (z a : R) (j n : Nat) :
    dotPowers f j (powersWithNext z a n).1=a*(∑ i∈Finset.range n,f (j+i)*z^i) := by
  induction n generalizing a j with
  | zero => simp [powersWithNext,dotPowers]
  | succ n ih =>
    rw [powersWithNext,dotPowers,ih,Finset.sum_range_succ']
    simp only [Nat.add_zero,pow_zero,mul_one]
    have eq : (∑ i∈Finset.range n,f (j+(i+1))*z^(i+1)) =
        z*(∑ i∈Finset.range n,f (j+1+i)*z^i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [show j+(i+1)=j+1+i by omega,pow_succ]
      ring
    rw [eq]
    ring

theorem groupHorner_eval (f : Nat→R) (z : R) (m j k : Nat) :
    groupHorner f (powersWithNext z (numR 1) m).1 (powersWithNext z (numR 1) m).2 m j k=
      ∑ i∈Finset.range (k*m),f (j+i)*z^i := by
  induction k generalizing j with
  | zero => simp [groupHorner]
  | succ k ih =>
    rw [groupHorner,dotPowers_eval,ih,show (k+1)*m=m+k*m by rw [Nat.add_mul,one_mul,add_comm],Finset.sum_range_add]
    simp only [powersWithNext_end,native_num,Nat.cast_one,one_mul,Finset.mul_sum,Nat.add_assoc,pow_add]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem groupHorner_append (f : Nat→R) (p : List R) (z : R) (w j k l : Nat) :
    groupHorner f p z w j (k+l)=
      groupHorner f p z w j k+z^k*groupHorner f p z w (j+k*w) l := by
  induction k generalizing j with
  | zero => simp [groupHorner]
  | succ k ih =>
    rw [Nat.succ_add]
    change dotPowers f j p+z*groupHorner f p z w (j+w) (k+l)=
      (dotPowers f j p+z*groupHorner f p z w (j+w) k)+z^(k+1)*groupHorner f p z w (j+(k+1)*w) l
    rw [ih,pow_succ]
    have off : (j+w)+k*w=j+(k+1)*w := by rw [Nat.add_mul,one_mul]; omega
    rw [off]
    ring

theorem blockedTape_eval (rows : List (List Int)) (n k : Nat) (s z : R) (h : n+1≤k*10) :
    blockedTape rows n k s z (powersWithNext z (numR 1) 10)=
      evalCoeffs (fun i : Fin (n+1)=>(readZColumn rows i.val).eval₂ (Int.castRingHom R) s) z := by
  rw [blockedTape,groupHorner_eval]
  simp only [Nat.zero_add]
  let f : Nat→R := fun j=>(if j≤n then horner s (jetColumn rows j) else numR 0)*z^j
  have zero (j : Nat) (hn : j∉Finset.range (n+1)) : f j=0 := by
    have jn : ¬j≤n := by rw [Finset.mem_range] at hn; omega
    simp [f,jn]
  have eq := Finset.sum_subset (Finset.range_mono h) (fun j _ hj=>zero j hj)
  change (∑ j ∈ Finset.range (k*10),f j)=_
  rw [←eq,evalCoeffs]
  rw [←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  have e : i.val≤n := by have := i.isLt; omega
  simp only [f,ite_eq_left e,readZColumn,polyList_eval]
  exact congrArg (·*z^i.val) (ure_horner s _).symm

theorem packetPoly_eval (s : R) (a : List Nat) : packetPoly s a=ure (fun n:Nat=>(n:R)) s a := by
  induction a with
  | nil => simp [packetPoly,ure]
  | cons c a ih =>
    change numR c+s*packetPoly s a=(c:R)+s*ure (fun n:Nat=>(n:R)) s a
    rw [ih,native_num]

end Evaluation

#print axioms blockedTape_cached_map
#print axioms blockedTape_eval

end RKResearch.Certified.MixedResidue.AAFour
end
