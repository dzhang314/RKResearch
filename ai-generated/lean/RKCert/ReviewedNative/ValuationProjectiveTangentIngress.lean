module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace RKResearch.Certified.ValuationProjectiveTangent

open MvPolynomial
open scoped BigOperators

/-- For an integral normalized input, the first homogeneous part vanishes
in the residue ring. The calculation uses a nonzero scale, not a uniformizer. -/
theorem homogeneous_initial_vanishes {ι D R : Type*} [CommRing D] [IsDomain D]
    [CommRing R] (ρ : D →+* R) (t : D) (tnz : t≠0) (small : ρ t=0)
    (y : ι → D) (F : MvPolynomial ι D) (d : ℕ) (Fhom : F.IsHomogeneous d)
    (T : ℕ → MvPolynomial ι D) (A : Finset ℕ)
    (hom : ∀n∈A, (T n).IsHomogeneous (d+(n+1)))
    (atPoint : F.eval (t • y)+(∑ n∈A,(T n).eval (t • y))=0) :
    F.eval₂ ρ (fun i=>ρ (y i))=0 := by
  have summands : (∑ n∈A,(T n).eval (t • y))=
      ∑ n∈A,t^d*(t^(n+1)*(T n).eval y) := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [(hom n hn).eval_smul,pow_add,mul_assoc]
  rw [Fhom.eval_smul,summands,←Finset.mul_sum,←mul_add] at atPoint
  have normalized : F.eval y+(∑ n∈A,t^(n+1)*(T n).eval y)=0 :=
    (mul_eq_zero.mp atPoint).resolve_left (pow_ne_zero _ tnz)
  have lifted : ρ (F.eval y)+(∑ n∈A,ρ (t^(n+1)*(T n).eval y))=0 := by
    simpa only [map_add,map_sum,map_zero] using congrArg ρ normalized
  have higher : (∑ n∈A,ρ (t^(n+1)*(T n).eval y))=0 := by
    apply Finset.sum_eq_zero
    intro n _
    rw [map_mul,map_pow,pow_succ,small,mul_zero,zero_mul]
  rw [higher,add_zero,MvPolynomial.eval₂_comp] at lifted
  exact lifted

/-- A nonzero local displacement vector has a normalized integral
representative with one coordinate exactly one. No assumption of discrete
valuation or bounds on the ramification index is made. -/
theorem maximal_coordinate_normalization {ι K : Type*} [Fintype ι] [Field K]
    (V : ValuationSubring K) (x : ι → V)
    (small : ∀i, x i∈IsLocalRing.maximalIdeal V) (active : ∃i,x i≠0) :
    ∃ (i : ι) (y : ι → V), x i≠0 ∧ (IsLocalRing.residue V) (x i)=0 ∧
      y i=1 ∧ x=x i • y := by
  classical
  obtain ⟨j,jnz⟩:=active
  let v := V.valuation
  obtain ⟨i,_,largest⟩ := Finset.exists_max_image Finset.univ (fun k=>v (x k : K))
    ⟨j,Finset.mem_univ j⟩
  have hn : (x i : K)≠0 := by
    intro bad
    have h := largest j (Finset.mem_univ j)
    rw [bad,map_zero] at h
    exact jnz (Subtype.ext (v.zero_iff.mp (le_zero_iff.mp h)))
  have integral (k : ι) : (x k : K)/(x i : K)∈V := by
    apply V.mem_of_valuation_le_one
    change v ((x k : K)/(x i : K))≤1
    rw [map_div₀,div_le_one₀ (v.pos_iff.mpr hn)]
    exact largest k (Finset.mem_univ k)
  let y (k : ι) : V := ⟨(x k : K)/(x i : K),integral k⟩
  refine ⟨i,y,?_,(IsLocalRing.residue_eq_zero_iff (x i)).mpr (small i),?_,?_⟩
  · intro h
    apply hn
    rw [h]
    rfl
  · apply Subtype.ext
    change (x i : K)/(x i : K)=1
    exact div_self hn
  · funext k
    apply Subtype.ext
    change (x k : K)=(x i : K)*((x k : K)/(x i : K))
    rw [mul_comm,div_mul_cancel₀ _ hn]

/-- Each nontrivial local solution gives a common projective residue point
for the original first homogeneous parts. A certificate ruling out such
points therefore works over every valued extension. -/
theorem common_residue_direction {ι J K : Type*} [Fintype ι] [Field K]
    (V : ValuationSubring K) (x : ι → V)
    (small : ∀i, x i∈IsLocalRing.maximalIdeal V) (active : ∃i,x i≠0)
    (F : J → MvPolynomial ι V) (d : J → ℕ) (Fhom : ∀j,(F j).IsHomogeneous (d j))
    (T : J → ℕ → MvPolynomial ι V) (A : J → Finset ℕ)
    (hom : ∀ j n, n∈A j → (T j n).IsHomogeneous (d j+(n+1)))
    (atPoint : ∀j,(F j).eval x+(∑ n∈A j,(T j n).eval x)=0) :
    ∃ r : ι → IsLocalRing.ResidueField V, (∃i,r i=1) ∧
      ∀j,(F j).eval₂ (IsLocalRing.residue V) r=0 := by
  obtain ⟨i,y,tnz,tsmall,yi,xy⟩ := maximal_coordinate_normalization V x small active
  let ρ := IsLocalRing.residue V
  refine ⟨fun k=>ρ (y k),⟨i,by
    change ρ (y i)=1
    rw [yi,map_one]⟩,?_⟩
  intro j
  have original := atPoint j
  rw [xy] at original
  exact homogeneous_initial_vanishes ρ (x i) tnz tsmall y (F j) (d j) (Fhom j)
    (T j) (A j) (hom j) original

end RKResearch.Certified.ValuationProjectiveTangent
