module

public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Group.Int.Units

@[expose] public section
namespace RKResearch.Certified.ValuationPrimeResidue

open Polynomial

/-- A characteristic-zero field, not assumed algebraic over ℚ, admits a
valuation ring of every prime residue characteristic. -/
theorem exists_prime_residue {K : Type*} [Field K] [CharZero K]
    {p : ℕ} (hp : p.Prime) : ∃ V : ValuationSubring K, CharP (IsLocalRing.ResidueField V) p := by
  let f := Int.castRingHom K
  let Z := f.range
  let e : ℤ ≃+* Z := RingEquiv.ofBijective f.rangeRestrict
    ⟨fun a b eq=>Int.cast_injective (congrArg Subtype.val eq),f.rangeRestrict_surjective⟩
  let I : Ideal Z := Ideal.span {(p:Z)}
  have proper : I≠⊤ := by
    intro top
    have h : IsUnit (p:Z) := Ideal.span_singleton_eq_top.mp top
    have hz : IsUnit (p:ℤ) := by simpa only [map_natCast] using h.map e.symm
    have one : p=1 := by simpa only [Int.natAbs_natCast] using Int.isUnit_iff_natAbs_eq.mp hz
    exact hp.ne_one one
  obtain ⟨V,_,cover⟩ := Ideal.image_subset_nonunits_valuationSubring I proper
  have p_nonunit : (p:K)∈V.nonunits := cover
    ⟨(p:Z),Ideal.subset_span (Set.mem_singleton _),by simp⟩
  have small : (p:V)∈IsLocalRing.maximalIdeal V :=
    (ValuationSubring.coe_mem_nonunits_iff (A:=V)).mp (by simpa using p_nonunit)
  refine ⟨V,(CharP.charP_iff_prime_eq_zero hp).2 ?_⟩
  rw [←map_natCast (IsLocalRing.residue V)]
  exact (IsLocalRing.residue_eq_zero_iff _).2 small

/-- All roots of a monic integral polynomial in the ambient algebraically
closed field are integral; hence it already splits over the valuation ring. -/
theorem monic_splits {K : Type*} [Field K] [IsAlgClosed K]
    (V : ValuationSubring K) {f : V[X]} (hf : f.Monic) : f.Splits := by
  let i := algebraMap V K
  have inj : Function.Injective i := fun a b e=>Subtype.ext e
  have hs : (f.map i).Splits := IsAlgClosed.splits _
  refine hs.of_splits_map_of_injective inj ?_
  intro a ha
  have root : (f.map i).IsRoot a := (mem_roots (hf.map i).ne_zero).mp ha
  have ni : IsIntegral V a := ⟨f,hf,by
    change f.eval₂ i a=0
    rw [←eval_map]
    exact root⟩
  have int : a∈V := (Subring.isIntegrallyClosed_iff (S:=V)).mp inferInstance ni
  exact ⟨⟨a,int⟩,rfl⟩

/-- Every residue root of a monic integral polynomial lifts inside an
algebraically closed valued field, without completeness. -/
theorem lift_residue_root {K : Type*} [Field K] [IsAlgClosed K]
    (V : ValuationSubring K) {f : V[X]} (hf : f.Monic)
    {r : IsLocalRing.ResidueField V} (hr : (f.map (IsLocalRing.residue V)).IsRoot r) :
    ∃ x : V,f.IsRoot x ∧ IsLocalRing.residue V x=r := by
  let ρ := IsLocalRing.residue V
  have nz : f.map ρ≠0 := (hf.map ρ).ne_zero
  have rmem : r∈(f.map ρ).roots := (mem_roots nz).mpr hr
  rw [(monic_splits V hf).roots_map_of_ne_zero nz] at rmem
  obtain ⟨a,ha,eq⟩ := Multiset.mem_map.mp rmem
  exact ⟨a,(mem_roots hf.ne_zero).mp ha,eq⟩

/-- If the residue root is simple, the selected integral lift is unique.
This is the algebraic form of the simple-root step used in recentering. -/
theorem lift_simple_residue_root {K : Type*} [Field K] [IsAlgClosed K]
    (V : ValuationSubring K) {f : V[X]} (hf : f.Monic)
    {r : IsLocalRing.ResidueField V} (hr : (f.map (IsLocalRing.residue V)).IsRoot r)
    (simple : (f.map (IsLocalRing.residue V)).derivative.eval r≠0) :
    ∃! x : V,f.IsRoot x ∧ IsLocalRing.residue V x=r := by
  let ρ := IsLocalRing.residue V
  obtain ⟨a,fa,ar⟩ := lift_residue_root V hf hr
  refine ⟨a,⟨fa,ar⟩,?_⟩
  intro b hb
  obtain ⟨fb,br⟩ := hb
  obtain ⟨q,eq⟩ := dvd_iff_isRoot.mpr fa
  have compare : (f.map ρ).derivative.eval r=(q.map ρ).eval r := by
    rw [eq,Polynomial.map_mul,derivative_mul]
    have rα : ρ a=r := ar
    simp [rα]
  have qnz : q.eval b≠0 := by
    intro z
    apply simple
    change (f.map ρ).derivative.eval r=0
    rw [compare,←br,eval_map_apply,z,map_zero]
  have pr : (b-a)*q.eval b=0 := by
    have root : f.eval b=0 := fb
    simpa only [eq,eval_mul,eval_sub,eval_X,eval_C] using root
  exact sub_eq_zero.mp ((mul_eq_zero.mp pr).resolve_right qnz)

end RKResearch.Certified.ValuationPrimeResidue
