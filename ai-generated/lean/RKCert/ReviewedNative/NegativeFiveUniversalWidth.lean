module
public import RKCert.ReviewedNative.LocalizedBooleanDefect
public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.Linarith

@[expose] public section
namespace RKResearch.Certified.NegativeFiveUniversalWidth

open RKResearch.Certified.OrderThreePrefixRing OrderThreeDeterminantIdeal PrefixRowModule
open scoped Matrix Classical BigOperators
noncomputable section
abbrev R := Zsqrtd (-5)
def alpha : R := Zsqrtd.sqrtd
def defects : Fin 2→R := ![2,alpha]

/-- The two actual defects of 2 and sqrt(-5) generate the ideal;
the parity of the consecutive products supplies the coefficient of 2. -/
theorem defect_two_generators :
    Submodule.span R (Set.range fun i=> (defects i)^2-defects i)=
      (defectIdeal R : Submodule R R) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Ideal.subset_span ⟨defects i,rfl⟩
  · apply Ideal.span_le.mpr
    rintro _ ⟨z,rfl⟩
    have hdiv (n : ℤ) : 2 ∣ n*(n-1) := by
      have h := Int.two_dvd_mul_add_one (n-1)
      convert h using 1 <;> ring
    obtain ⟨u,hu⟩ := hdiv z.re
    obtain ⟨v,hv⟩ := hdiv z.im
    let a : R := ⟨u-5*v,z.re*z.im⟩
    let b : R := ⟨z.im,0⟩
    have he : z^2-z = a*((defects 0)^2-defects 0)+b*((defects 1)^2-defects 1) := by
      ext <;> simp [a,b,defects,alpha,pow_two,Zsqrtd.sqrtd,Zsqrtd.re_mul,Zsqrtd.im_mul] <;>
        first | (ring;done) | linear_combination hu-5*hv
    change z^2-z ∈ Submodule.span R _
    rw [he]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0,rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1,rfl⟩))

def parityHom : R→+*ZMod 2 :=
  Zsqrtd.lift ⟨1,by decide⟩

theorem defect_in_parity_ker (g : R) (hg : g∈defectIdeal R) : parityHom g=0 := by
  have h : defectIdeal R≤RingHom.ker parityHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨a,rfl⟩
    change parityHom (a^2-a)=0
    rw [map_sub,map_pow]
    generalize parityHom a = z
    fin_cases z <;> decide
  exact h hg

theorem norm_nonneg (g : R) : 0≤g.norm := by
  rw [Zsqrtd.norm_def]
  nlinarith [sq_nonneg g.re,sq_nonneg g.im]

/-- A principal generator would divide both 2 and the defect of alpha.
Its positive norm divides 4, so the imaginary part vanishes; divisibility
of the imaginary coordinate -1 then forces a unit, contrary to parity. -/
theorem defect_not_principal (g : R) : defectIdeal R≠Ideal.span ({g}:Set R) := by
  intro h
  have htwo : (2:R)∈defectIdeal R := by
    have hh : ((2:R)^2-2)∈defectIdeal R := Ideal.subset_span ⟨2,rfl⟩
    convert hh using 1 <;> norm_num
  have ha : alpha^2-alpha∈defectIdeal R := Ideal.subset_span ⟨alpha,rfl⟩
  have hg : g∈defectIdeal R := by rw [h]; exact Ideal.subset_span (by simp)
  rw [h,Ideal.mem_span_singleton] at htwo ha
  obtain ⟨q,hq⟩ := htwo
  obtain ⟨t,ht⟩ := ha
  have hn := congrArg Zsqrtd.norm hq
  have hn2 : (2:R).norm=4 := by decide +kernel
  rw [hn2,Zsqrtd.norm_mul] at hn
  have hqpos : 1≤q.norm := by
    have hnn := norm_nonneg q
    by_contra! hz
    have hzero : q.norm=0 := by omega
    rw [hzero,mul_zero] at hn
    norm_num at hn
  have hg4 : g.norm≤4 := by
    have hnn := norm_nonneg g
    nlinarith
  have him : g.im=0 := by
    rw [Zsqrtd.norm_def] at hg4
    by_contra hne
    have hh : 1≤g.im*g.im := by
      have hsgn : g.im≤-1 ∨ 1≤g.im := by omega
      rcases hsgn with hneg|hpos <;> nlinarith
    nlinarith [sq_nonneg g.re]
  have himt := congrArg Zsqrtd.im ht
  simp [alpha,pow_two,Zsqrtd.sqrtd,Zsqrtd.re_mul,Zsqrtd.im_mul,him] at himt
  have hunit : g.re=1 ∨ g.re=-1 := by
    have hdiv : g.re ∣ (-1:ℤ) := ⟨t.im,himt⟩
    have hdiv' : g.re ∣ (1:ℤ) := by simpa using dvd_neg.mpr hdiv
    have hunit : IsUnit g.re := isUnit_iff_dvd_one.mpr hdiv'
    exact Int.isUnit_eq_one_or hunit
  have hz := defect_in_parity_ker g hg
  rcases hunit with hu|hu <;> simp [parityHom,Zsqrtd.lift,hu,him] at hz

theorem universal_five :
    ∃ A : Matrix (Fin 5) (Fin 5) R,(∀ i j,i≤j→A i j=0) ∧
      (outputMap A 3).range=feasible R 3 :=
  exists_defect_chart defects defect_two_generators

theorem no_universal_four (A : Matrix (Fin 4) (Fin 4) R) :
    (outputMap A 3).range≠feasible R 3 := fun h=>
  defect_not_principal _ (four_stage_defect_principal A h)

/-- The 5-stage upper bound is sharp even among unrestricted stage
matrices, not merely explicit methods. -/
theorem universal_lower {s : ℕ} (A : Matrix (Fin s) (Fin s) R)
    (h : (outputMap A 3).range=feasible R 3) : 5≤s := by
  by_contra! hs
  obtain ⟨g,hg⟩ := at_most_four_stage_defect_principal (by omega : s≤4) A h
  exact defect_not_principal g hg

theorem norm_zero_imp (g : R) (h : g.norm=0) : g=0 := by
  rw [Zsqrtd.norm_def] at h
  ext <;> simp <;> nlinarith [sq_nonneg g.re,sq_nonneg g.im]

local instance : IsDomain R := by
  letI : NoZeroDivisors R := ⟨fun {a b} h=>by
    have he := congrArg Zsqrtd.norm h
    rw [Zsqrtd.norm_mul,Zsqrtd.norm_zero] at he
    rcases mul_eq_zero.mp he with ha|hb
    · exact Or.inl (norm_zero_imp a ha)
    · exact Or.inr (norm_zero_imp b hb)⟩
  exact NoZeroDivisors.to_isDomain R

theorem defect_pair : defectIdeal R=Ideal.span {(2:R),alpha^2-alpha} := by
  have he : Set.range (fun i : Fin 2=>(defects i)^2-defects i)={(2:R),alpha^2-alpha} := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [defects,show (2:R)^2-2=2 by ring]
    · intro hz
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
      rcases hz with rfl|rfl
      · exact ⟨0,by simp [defects]; ring⟩
      · exact ⟨1,rfl⟩
  have hh : Ideal.span (Set.range (fun i : Fin 2=>(defects i)^2-defects i))=defectIdeal R :=
    defect_two_generators
  rw [←hh,he]

variable {S : Type*} [CommRing S] [Algebra R S]
variable (P : Ideal R) [P.IsMaximal] [IsLocalization.AtPrime S P]
include P

theorem localized_defect_pair :
    defectIdeal S=Ideal.span {algebraMap R S 2, (algebraMap R S alpha)^2-algebraMap R S alpha} := by
  rw [defectIdeal_localization (S:=S) P.primeCompl,defect_pair,Ideal.map_span]
  simp [Set.image_insert_eq,Set.image_singleton]

/-- Every maximal localization admits a four-stage universal ERK.
If 2 is inverted use its defect; otherwise 15 is inverted and
the defect of alpha divides 2 because its norm is 30. -/
theorem localized_four :
    ∃ A : Matrix (Fin 4) (Fin 4) S,(∀ i j,i≤j→A i j=0) ∧
      (outputMap A 3).range=feasible S 3 := by
  let f := algebraMap R S
  by_cases h2 : (2:R)∈P
  · have h15 : (15:R)∉P := by
      intro h15
      have h14 := P.mul_mem_left (7:R) h2
      have h1 : (1:R)∈P := by
        have he : (15:R)-7*2=1 := by decide +kernel
        rw [←he]
        exact P.sub_mem h15 h14
      exact (inferInstance : P.IsMaximal).ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
    have hu : IsUnit (f 15) := IsLocalization.map_units (M:=P.primeCompl) S ⟨15,h15⟩
    let d : S := (f alpha)^2-f alpha
    let I : Ideal S := Ideal.span {d}
    have hd : d∈I := Ideal.subset_span (by simp)
    have he : (alpha^2-alpha)* (⟨-5,1⟩:R)=15*2 := by decide +kernel
    have hef := congrArg f he
    simp only [map_mul,map_sub,map_pow] at hef
    have hm : f 15*f 2∈I := by
      rw [←hef]
      exact Ideal.mul_mem_right _ _ hd
    have hm2 : f 2∈I := (I.smul_mem_iff_of_isUnit hu).mp hm
    have hI : defectIdeal S=I := by
      rw [localized_defect_pair (S:=S) P]
      apply le_antisymm
      · apply Ideal.span_le.mpr
        rintro x (rfl|rfl)
        · exact hm2
        · exact hd
      · apply Ideal.span_le.mpr
        intro x hx
        have hx' : x=d := by simpa [I] using hx
        rw [hx']
        exact Ideal.subset_span (by simp [d,f])
    apply exists_defect_chart (x:=(![f alpha]:Fin 1→S))
    change Ideal.span (Set.range (fun i : Fin 1=>(![f alpha] i)^2-![f alpha] i))=defectIdeal S
    rw [hI]
    congr 1
    ext z
    constructor
    · rintro ⟨i,rfl⟩; fin_cases i; simp [I,d]
    · intro hz; simp only [Set.mem_singleton_iff] at hz
      refine ⟨0,?_⟩
      simpa [d] using hz.symm
  · have hu : IsUnit (f 2) := IsLocalization.map_units (M:=P.primeCompl) S ⟨2,h2⟩
    have h2d : (f 2)^2-f 2=f 2 := by rw [←map_pow,←map_sub]; congr 1
    have hI : defectIdeal S=⊤ := by
      apply Ideal.eq_top_of_isUnit_mem (defectIdeal S) _ hu
      rw [←h2d]
      exact Ideal.subset_span ⟨f 2,rfl⟩
    apply exists_defect_chart (x:=(![f 2]:Fin 1→S))
    change Ideal.span (Set.range (fun i : Fin 1=>(![f 2] i)^2-![f 2] i))=defectIdeal S
    rw [hI]
    apply Ideal.eq_top_of_isUnit_mem _ _ hu
    apply Ideal.subset_span
    exact ⟨0,by simpa using h2d⟩

theorem localized_lower {s : ℕ} (A : Matrix (Fin s) (Fin s) S)
    (h : (outputMap A 3).range=feasible S 3) : 4≤s := by
  by_contra! hs
  have hz := at_most_three_stage_defect_zero (by omega : s≤3) A h
  have h2 : (2:R)∈defectIdeal R := by
    have hh : (2:R)^2-2∈defectIdeal R := Ideal.subset_span ⟨2,rfl⟩
    convert hh using 1 <;> norm_num
  have hm : algebraMap R S 2∈defectIdeal S := by
    rw [defectIdeal_localization (S:=S) P.primeCompl]
    exact Ideal.mem_map_of_mem _ h2
  rw [hz] at hm
  have hm0 : algebraMap R S 2=0 := hm
  have hinj := IsLocalization.injective S (Ideal.primeCompl_le_nonZeroDivisors P)
  have h2z : (2:R)=0 := hinj (by simpa using hm0)
  exact (by decide +kernel : (2:R)≠0) h2z

end
end RKResearch.Certified.NegativeFiveUniversalWidth
