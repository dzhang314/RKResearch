module
public import SDIRKSevenPackedConvolution
public import SDIRKSevenAALocalHornerSound
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.PackedConvolution

open Polynomial
open scoped BigOperators

noncomputable section

/-- Early logical source for the packed positive integer product. Its
coefficient comparison is completely independent of the machine code. -/
def natPoly : List Nat→Nat[X]
  | []=>0
  | a::l=>C a+X*natPoly l

theorem natPoly_eval (B : Nat) (l : List Nat) : (natPoly l).eval B=pack B l := by
  induction l with
  | nil => simp [natPoly,pack]
  | cons a l ih =>
    change (C a+X*natPoly l).eval B=a+B*pack B l
    rw [eval_add,eval_C,eval_mul,eval_X,ih]

theorem natPoly_eval_one (l : List Nat) : (natPoly l).eval 1=l.sum := by
  induction l with
  | nil => simp [natPoly]
  | cons a l ih => simp [natPoly,ih]

theorem natPoly_degree {l : List Nat} (h : l≠[]) : (natPoly l).natDegree<l.length := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    cases l with
    | nil => simp [natPoly]
    | cons b l =>
      have n : (natPoly (b::l)).natDegree < (b::l).length := ih (by simp)
      have hd : (X*natPoly (b::l):Nat[X]).natDegree≤1+(natPoly (b::l)).natDegree :=
        natDegree_mul_le.trans (Nat.add_le_add_right natDegree_X_le _)
      change (C a+X*natPoly (b::l)).natDegree<(a::b::l).length
      have q := natDegree_add_le (C a) (X*natPoly (b::l))
      rw [natDegree_C] at q
      simp only [List.length_cons] at n ⊢
      omega

theorem digits_pack (B : Nat) (Bp : 0<B) (xs : List Nat) (lt : ∀ x∈xs,x<B) :
    digits B xs.length (pack B xs)=xs := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    have a0 : a<B := lt a (by simp)
    change (a+B*pack B l)%B :: digits B l.length ((a+B*pack B l)/B)=_
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a0,Nat.add_mul_div_left _ _ Bp,Nat.div_eq_of_lt a0,
      Nat.zero_add,ih (fun b hb=>lt b (by simp [hb]))]

theorem pack_ofFn (B n : Nat) (f : Fin n→Nat) :
    pack B (List.ofFn f)=∑ i : Fin n,f i*B^i.val := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [List.ofFn_succ,Fin.sum_univ_succ]
    change f 0+B*pack B (List.ofFn (f∘Fin.succ))=_
    rw [ih]
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ,Finset.mul_sum,Function.comp_apply]
    apply congrArg (f 0+·)
    exact Finset.sum_congr rfl (fun i _=>by ring)

theorem coeff_le_eval_one (p : Nat[X]) (i : Nat) : p.coeff i≤p.eval 1 := by
  by_cases ih : i≤p.natDegree
  · rw [eval_eq_sum_range]
    simp only [one_pow,mul_one]
    exact Finset.single_le_sum (fun j _=>Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le ih))
  · rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge ih)]
    exact Nat.zero_le _

theorem digits_zero (B n : Nat) : digits B n 0=List.ofFn (fun _ : Fin n=>0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.ofFn_succ]; simp only [digits,Nat.zero_mod,Nat.zero_div,ih]

/-- Every decoded digit is the exact raw natural convolution coefficient,
under a genuine no-carry guard. This is stronger than matching modulo
101 at one sampled integer. -/
theorem packedProd_exact (a b : List Nat) (ok : packedProdCheck a b=true) :
    packedProd a b=List.ofFn (fun i : Fin (a.length+b.length)=>(natPoly a*natPoly b).coeff i.val) := by
  let p := natPoly a*natPoly b
  let n := a.length+b.length
  by_cases az : a=[]
  · subst a
    simp [packedProd,pack,natPoly,digits_zero]
  by_cases bz : b=[]
  · subst b
    simp [packedProd,pack,natPoly,digits_zero]
  have dn : p.natDegree<n := by
    unfold p n
    exact lt_of_le_of_lt natDegree_mul_le (Nat.add_lt_add (natPoly_degree az) (natPoly_degree bz))
  have mass : p.eval 1<carryBase := by
    unfold p; rw [eval_mul,natPoly_eval_one,natPoly_eval_one]
    exact of_decide_eq_true ok
  let q := fun i : Fin n=>p.coeff i.val
  have eqP : pack carryBase (List.ofFn q)=p.eval carryBase := by
    rw [pack_ofFn,eval_eq_sum_range' dn]
    exact Fin.sum_univ_eq_sum_range (fun i:Nat=>p.coeff i*carryBase^i) n
  have bd : ∀ x∈List.ofFn q,x<carryBase := by
    rintro x m
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m
    exact (coeff_le_eval_one p i).trans_lt mass
  have pp := digits_pack carryBase (by decide) (List.ofFn q) bd
  rw [List.length_ofFn,eqP] at pp
  change digits carryBase n (pack carryBase a*pack carryBase b)=List.ofFn q
  rw [←natPoly_eval,←natPoly_eval,←eval_mul]
  exact pp

#print axioms packedProd_exact
end
end RKResearch.PackedConvolution
end
