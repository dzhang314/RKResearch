module

public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Tactic.Ring

@[expose] public section

/-! A weighted polynomial center gives an integral first blowup
coordinate. All lower mixed terms are already paid by the displayed
equation; congruence-only cancellations do not suffice. -/
namespace RKResearch.Certified.ValuationWeightedCenter
open scoped BigOperators

variable {K : Type*} [Field K]

/-- If the degree-m weighted block has unit pure-y coefficient and
y reduces to zero, y/x belongs to the valuation ring. No discreteness,
completeness, normalization of the value group or smallness of x is
assumed. The zero-x case is harmless in the stated division convention. -/
theorem ratio_mem_of_weighted_center (T : ValuationSubring K)
    (x y : T) (m : ℕ) (a : Fin (m+1)→T) (higher : T)
    (y_small : IsLocalRing.residue T y=0)
    (nonzero_top : IsLocalRing.residue T (a (Fin.last m))≠0)
    (equation : (∑ i : Fin (m+1), x^(m-i.val)*y^i.val*a i)+y^(m+1)*higher=0) :
    (y:K)/(x:K)∈T := by
  classical
  by_contra hn
  have ny : (y:K)≠0 := by
    intro z
    apply hn
    rw [z,zero_div]
    exact T.zero_mem
  have small : ((y:K)/(x:K))⁻¹∈T.nonunits :=
    T.inv_mem_nonunits_iff.mpr (Or.inr hn)
  obtain ⟨rm,rs⟩ :=
    (ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal (A:=T)).mp small
  let r : T:=⟨((y:K)/(x:K))⁻¹,rm⟩
  have r_small : IsLocalRing.residue T r=0 :=
    (IsLocalRing.residue_eq_zero_iff _).2 rs
  have xeq : x=r*y := by
    apply Subtype.ext
    change (x:K)=((y:K)/(x:K))⁻¹*(y:K)
    rw [inv_div,div_mul_cancel₀ _ ny]
  have nyT : y≠0 := by
    intro z
    exact ny (congrArg Subtype.val z)
  have terms (i : Fin (m+1)) :
      x^(m-i.val)*y^i.val*a i=y^m*(r^(m-i.val)*a i) := by
    rw [xeq,mul_pow]
    have len : m-i.val+i.val=m := Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)
    calc
      _=y^(m-i.val)*y^i.val*(r^(m-i.val)*a i) := by ring
      _=_ := by rw [←pow_add,len]
  have sum : (∑i : Fin (m+1),x^(m-i.val)*y^i.val*a i)=
      (∑i : Fin (m+1),y^m*(r^(m-i.val)*a i)) :=
    Finset.sum_congr rfl (fun i _=>terms i)
  rw [←Finset.mul_sum] at sum
  have product : y^m*((∑i : Fin (m+1),r^(m-i.val)*a i)+y*higher)=0 := by
    calc
      _=y^m*(∑i : Fin (m+1),r^(m-i.val)*a i)+y^(m+1)*higher := by
        rw [mul_add,pow_succ,mul_assoc]
      _=(∑i : Fin (m+1),x^(m-i.val)*y^i.val*a i)+y^(m+1)*higher := by
        rw [←sum]
      _=0 := equation
  have canceled : (∑i : Fin (m+1),r^(m-i.val)*a i)+y*higher=0 :=
    (mul_eq_zero.mp product).resolve_left (pow_ne_zero m nyT)
  let ρ:=IsLocalRing.residue T
  have hr : ρ r=0 := r_small
  have hy : ρ y=0 := y_small
  have reduced : (∑ i : Fin (m+1),(0:IsLocalRing.ResidueField T)^(m-i.val)*ρ (a i))=0 := by
    simpa only [map_add,map_mul,map_sum,map_pow,hr,hy,zero_mul,add_zero,map_zero]
      using congrArg ρ canceled
  have single : (∑ i : Fin (m+1),(0:IsLocalRing.ResidueField T)^(m-i.val)*ρ (a i))=
      ρ (a (Fin.last m)) := by
    rw [Finset.sum_eq_single (Fin.last m)]
    · simp
    · intro i _ ne
      have val_ne : i.val≠m := by
        intro val
        apply ne
        apply Fin.ext
        exact val
      have lt : i.val<m := lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) val_ne
      rw [zero_pow (Nat.ne_of_gt (Nat.sub_pos_of_lt lt)),zero_mul]
    · simp
  exact nonzero_top (single.symm.trans reduced)

end RKResearch.Certified.ValuationWeightedCenter
