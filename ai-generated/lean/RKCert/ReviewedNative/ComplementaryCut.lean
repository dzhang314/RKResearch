module

public import RKCert.ReviewedNative.NonsingularDIRKStageFloor
public import RKCert.ReviewedNative.RowAnnihilator
import Mathlib.Data.Nat.Find
import Lean.Elab.Tactic.Omega

public section

/-! # A single cut counts complementary kernel losses

Extend X by the Volterra images of all columns vanishing on the zero
diagonal sites. These directions are independent of X on every prefix,
so the cut argument reduces to one ordinary annihilator budget. -/

namespace RKResearch.Certified.Graded

open Module Reverse

variable {K : Type*} [Field K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K}
    {X Y : Submodule K (Fin s → K)}

private theorem cut_budget (U W S : Submodule K (Fin s → K))
    (rear : U ⊓ S ≤ annih W) (front : W ⊓ annih S ≤ annih U) :
    finrank K U + finrank K W ≤ s := by
  have side {D E T : Submodule K (Fin s → K)} (inc : D ⊓ T ≤ annih E) :
      finrank K (D ⊓ T : Submodule K (Fin s → K)) +
        finrank K (E ⊔ annih T : Submodule K (Fin s → K)) ≤ s := by
    have dis : E ⊔ annih T ≤ annih (D ⊓ T) := by
      apply sup_le _ (annih_antitone inf_le_right)
      rw [← annih_annih E]
      exact annih_antitone inc
    have cap := finrank_annih (D ⊓ T)
    rw [Fintype.card_fin] at cap
    have := Submodule.finrank_mono dis
    omega
  have a := side rear
  have b := side front
  rw [annih_annih] at b
  have cap := finrank_annih S
  rw [Fintype.card_fin] at cap
  have e := Submodule.finrank_sup_add_finrank_inf_eq U S
  have f := Submodule.finrank_sup_add_finrank_inf_eq W (annih S)
  omega

private theorem volterra_cut_budget (ha : A.IsLowerTriangular)
    (right : X ≤ (volterra A).ker) (left : Y ≤ annih (volterra A).range)
    (t : ℕ)
    (rear : ∀ x ∈ X, (∀ i : Fin s, i.val < t → x i = 0) → x ∈ annih Y)
    (front : ∀ y ∈ Y, (∀ i : Fin s, t ≤ i.val → y i = 0) → y ∈ annih X) :
    finrank K X + finrank K Y ≤ (zeroDiagonalSites A Finset.univ).card := by
  classical
  let Z := zeroDiagonalSites A Finset.univ
  let clip : (Fin s → K) →ₗ[K] (Z → K) := LinearMap.pi (fun i : Z => LinearMap.proj i.val)
  let g := (volterra A).comp clip.ker.subtype
  let R := g.range
  have off (z : clip.ker) (i : Fin s) (hi : A i i = 0) : z.val i = 0 :=
    congrFun (LinearMap.mem_ker.mp z.property)
      ⟨i, mem_zeroDiagonalSites_iff.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have inj : Function.Injective g := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    exact Subtype.ext (volterra_eq_zero_of_zeroDiagonal ha hz (off z))
  have split {x : Fin s → K} (hx : x ∈ X) (z : clip.ker) (m : ℕ)
      (zero : ∀ i : Fin s, i.val < m → (x + g z) i = 0) :
      ∀ i : Fin s, i.val < m → x i = 0 := by
    have first : ∀ i : Fin s, i.val < m → z.val i = 0 := by
      intro i
      induction i using Fin.strong_induction_on with
      | _ i ih =>
        intro lt
        by_cases hi : A i i = 0
        · exact off z i hi
        have h := volterra_support_pivot ha i z.val (fun j hj => ih j hj (by omega))
        have sq := volterra_pivot ha i (volterra A z.val) h.1
        have eq := volterra_pivot ha i (x + g z) (fun j hj => zero j (by omega))
        rw [map_add, LinearMap.mem_ker.mp (right hx), zero_add, zero i lt, mul_zero] at eq
        change volterra A (volterra A z.val) i = 0 at eq
        rw [sq, h.2] at eq
        simpa [hi] using eq
    intro i lt
    have eq := zero i lt
    change x i + volterra A z.val i = 0 at eq
    rwa [volterra_pivot ha i z.val (fun j hj => first j (by omega)), first i lt,
      mul_zero, add_zero] at eq
  have dis : Disjoint X R := Submodule.disjoint_def.mpr (by
    rintro _ hx ⟨z, rfl⟩
    have h := split (X.neg_mem hx) z s (by intro i _; simp only [neg_add_cancel, Pi.zero_apply])
    exact neg_eq_zero.mp (funext fun i => h i i.isLt))
  have sub : R ≤ (volterra A).range := by
    rintro _ ⟨z, rfl⟩
    exact ⟨z.val, rfl⟩
  have rY : R ≤ annih Y := by
    apply sub.trans
    rw [← annih_annih (volterra A).range]
    exact annih_antitone left
  let P := {i : Fin s // i.val < t}
  let S := (LinearMap.funLeft K K (Subtype.val : P → Fin s)).ker
  have a : (X ⊔ R) ⊓ S ≤ annih Y := by
    intro v hv
    obtain ⟨sum, hs⟩ := Submodule.mem_inf.mp hv
    obtain ⟨x, hx, r, hr, rfl⟩ := Submodule.mem_sup.mp sum
    apply (annih Y).add_mem _ (rY hr)
    apply rear x hx
    obtain ⟨z, rfl⟩ := hr
    exact split hx z t (fun i hi => congrFun (LinearMap.mem_ker.mp hs) ⟨i, hi⟩)
  have b : Y ⊓ annih S ≤ annih (X ⊔ R) := by
    intro y hy
    obtain ⟨mem, ys⟩ := Submodule.mem_inf.mp hy
    have stop (i : Fin s) (hi : t ≤ i.val) : y i = 0 := by
      rw [← row_coordinate y i]
      apply mem_annih.mp ys
      rw [LinearMap.mem_ker]
      funext j
      change coordinate (K:=K) i j.val = 0
      have neq : j.val ≠ i := by have := j.property; omega
      simp [coordinate, neq]
    apply mem_annih.mpr
    intro v hv
    obtain ⟨x, hx, r, hr, rfl⟩ := Submodule.mem_sup.mp hv
    rw [map_add, mem_annih.mp (front y mem stop) _ hx, mem_annih.mp (left mem) _ (sub hr),
      zero_add]
  have cap := cut_budget _ _ _ a b
  have add := Submodule.finrank_sup_add_finrank_inf_eq X R
  rw [dis.eq_bot, finrank_bot, Nat.add_zero] at add
  have dimR : finrank K R = finrank K clip.ker := LinearMap.finrank_range_of_inj inj
  have total := clip.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at total
  have zcap := Submodule.finrank_le clip.range
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at zcap
  change finrank K X + finrank K Y ≤ Z.card
  omega

/-- It suffices to separate the two supports only when neither vector
already annihilates the whole opposite space. Pure defects may survive. -/
theorem volterra_complementary_cut (ha : A.IsLowerTriangular)
    (right : X ≤ (volterra A).ker) (left : Y ≤ annih (volterra A).range)
    (cut : ∀ i : Fin s, ∀ x ∈ X, ∀ y ∈ Y,
      (∀ j, j < i → x j = 0) → (∀ j, i < j → y j = 0) →
      x ∈ annih Y ∨ y ∈ annih X) :
    finrank K X + finrank K Y ≤ (zeroDiagonalSites A Finset.univ).card := by
  classical
  let P (t : ℕ) := t = s ∨ ∃ y ∈ Y, (∀ j : Fin s, t < j.val → y j = 0) ∧ y ∉ annih X
  have ex : ∃ t, P t := ⟨s, Or.inl rfl⟩
  let t := Nat.find ex
  have le : t ≤ s := Nat.find_min' ex (Or.inl rfl)
  apply volterra_cut_budget ha right left t
  · intro x hx start
    by_cases ht : t = s
    · have eq : x = 0 := funext fun j => start j (by omega)
      rw [eq]
      exact (annih Y).zero_mem
    have hit : P t := Nat.find_spec ex
    obtain ⟨y, hy, stop, live⟩ := hit.resolve_left ht
    exact (cut ⟨t, by omega⟩ x hx y hy start stop).resolve_right live
  · intro y hy stop
    by_cases ht : t = 0
    · have eq : y = 0 := funext fun j => stop j (by omega)
      rw [eq]
      exact (annih X).zero_mem
    by_contra live
    exact Nat.find_min ex (show t-1 < t by omega)
      (Or.inr ⟨y, hy, fun j hj => stop j (by omega), live⟩)

end RKResearch.Certified.Graded
