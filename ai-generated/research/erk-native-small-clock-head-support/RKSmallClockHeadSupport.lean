module

public import RKCert.ReviewedNative.WeightedClockBand
public import RKCert.ReviewedNative.RowAnnihilator
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # A short-supported row cannot annihilate two paid clock traces -/
namespace RKResearch.Certified.Graded.HeadFiber
open Reverse Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open scoped BigOperators Classical

noncomputable section
variable {K : Type*} [Field K] {s m : ℕ}
variable {c h w : Fin s→K}

/-- The original physical support. Distinct clocks are counted separately. -/
def physicalSupport (v : Fin s→K) : Finset (Fin s) := by
  classical
  exact Finset.univ.filter (fun i=>v i≠0)

@[simp] theorem mem_physicalSupport (i : Fin s) :
    i∈physicalSupport h ↔ h i≠0 := by
  classical
  simp [physicalSupport]

/-- Adequately many polynomial tests separate all the actual clock
sums on the support of a row. The secondary column is arbitrary. -/
theorem clock_fibre_pairing_zero_of_paid_band
    (few : (weightedSites c h).card≤m)
    (pay : ∀ P : K[X], P.natDegree<m → row h (weightedEval c w P)=0)
    (x : K) (hx : x∈weightedSites c h) : row (blockMask c x h) w=0 := by
  classical
  let D := weightedSites c h
  let f : K→K := fun y=>if y=x then 1 else 0
  let P := Lagrange.interpolate D id f
  have value (y : K) (hy : y∈D) : P.eval y=f y :=
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) hy
  have pn : P≠0 := by
    intro z
    have k := value x hx
    simp [z,f] at k
  have pd : P.natDegree<m :=
    ((natDegree_lt_iff_degree_lt pn).mpr
      (Lagrange.degree_interpolate_lt f (Set.injOn_id _))).trans_le few
  have formula : row (blockMask c x h) w=row h (weightedEval c w P) := by
    simp only [row_apply,dotProduct,weightedEval_apply]
    apply Finset.sum_congr rfl
    intro i _
    by_cases nz : h i=0
    · simp [blockMask,nz]
    · rw [value _ (mem_weightedSites.mpr ⟨i,nz,rfl⟩)]
      by_cases e : c i=x <;> simp [blockMask,f,e]
  rw [formula,pay P pd]

private theorem clock_fibre_pairing_active_sum (x : K) :
    row (blockMask c x h) w=
      ∑ i∈(physicalSupport h).filter (fun i=>c i=x),h i*w i := by
  classical
  simp only [row_apply,dotProduct]
  symm
  calc
    _ = ∑ i∈(physicalSupport h).filter (fun i=>c i=x),(blockMask c x h) i*w i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [blockMask,(Finset.mem_filter.mp hi).2]
    _ = ∑ i,(blockMask c x h) i*w i := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      by_cases eq : c i=x
      · have zero : h i=0 := by
          by_contra nz
          exact hi (Finset.mem_filter.mpr ⟨(mem_physicalSupport i).mpr nz,eq⟩)
        simp [blockMask,zero]
      · simp [blockMask,eq]

/-- If each actual supported clock has zero sum, it costs at least
two distinct original physical coordinates. -/
theorem balanced_clock_support_two_per_fibre
    (balanced : ∀ x∈weightedSites c h, row (blockMask c x h) 1=0) :
    2*(weightedSites c h).card≤(physicalSupport h).card := by
  classical
  let S := physicalSupport h
  let D := weightedSites c h
  have tally : S.card=∑ x∈D,(S.filter (fun i=>c i=x)).card :=
    Finset.card_eq_sum_card_image c S
  have each (x : K) (hx : x∈D) : 2≤(S.filter (fun i=>c i=x)).card := by
    obtain ⟨i,nz,eq⟩ := mem_weightedSites.mp hx
    have mem : i∈S.filter (fun j=>c j=x) :=
      Finset.mem_filter.mpr ⟨(mem_physicalSupport i).mpr nz,eq⟩
    by_contra! small
    have pos : 0<(S.filter (fun j=>c j=x)).card := Finset.card_pos.mpr ⟨i,mem⟩
    obtain ⟨j,single⟩ := Finset.card_eq_one.mp
      (show (S.filter (fun j=>c j=x)).card=1 by omega)
    have eqI : i=j := by rw [single] at mem; exact Finset.mem_singleton.mp mem
    have b := balanced x hx
    rw [clock_fibre_pairing_active_sum,single,Finset.sum_singleton,Pi.one_apply,mul_one,←eqI] at b
    exact nz b
  have budget : (∑ _∈D,(2:ℕ))≤∑ x∈D,(S.filter (fun i=>c i=x)).card :=
    Finset.sum_le_sum (fun x hx=>each x hx)
  rw [←tally,Finset.sum_const,Nat.nsmul_eq_mul] at budget
  change 2*D.card≤S.card
  omega

/-- A row supported on at most five original positions cannot kill
the full local two-trace space, if all scalar powers of degrees
0–4 and both head marks of degrees 0–1 are paid. Scalar payment
kills the clock sums first, leaving at most two actual clocks.
The second payment kills their head sums. -/
theorem short_supported_clock_head_annihilator_zero
    {V : Submodule K (Fin s→K)} (ann : h∈annih V)
    (short : (physicalSupport h).card≤5)
    (scalar : ∀ P : K[X], P.natDegree<5 → weightedEval c (1:Fin s→K) P∈V)
    (head : ∀ P : K[X], P.natDegree<2 → weightedEval c w P∈V)
    (localTrace : ∀ x, ∀ v∈V, ∃ a b : K, ∀ i, c i=x → h i≠0 → v i=a+b*w i)
    (fibre : ∀ x (v : Fin s→K), ∃ u∈V, ∀ i, c i=x → u i=v i) :
    h=0 := by
  classical
  let D := weightedSites c h
  have few : D.card≤5 := (Finset.card_image_le).trans short
  have mass (x : K) (hx : x∈D) : row (blockMask c x h) 1=0 :=
    clock_fibre_pairing_zero_of_paid_band few (fun P hp=>mem_annih.mp ann _ (scalar P hp)) x hx
  have twice := balanced_clock_support_two_per_fibre mass
  have clockCap : D.card≤2 := by
    change 2*D.card≤(physicalSupport h).card at twice
    omega
  have first (x : K) (hx : x∈D) : row (blockMask c x h) w=0 :=
    clock_fibre_pairing_zero_of_paid_band clockCap (fun P hp=>mem_annih.mp ann _ (head P hp)) x hx
  funext i
  change h i=0
  by_contra nz
  let x := c i
  have hx : x∈D := mem_weightedSites.mpr ⟨i,nz,rfl⟩
  obtain ⟨u,hu,read⟩ := fibre x (coordinate (K:=K) i)
  obtain ⟨a,b,F⟩ := localTrace x u hu
  have lhs : row (blockMask c x h) u=
      a*row (blockMask c x h) 1+b*row (blockMask c x h) w := by
    simp only [row_apply,dotProduct,Pi.one_apply,mul_one,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases eq : c j=x
    · by_cases zero : h j=0
      · simp [blockMask,zero]
      · simp [blockMask,eq,F j eq zero]
        ring
    · simp [blockMask,eq]
  rw [mass x hx,first x hx,mul_zero,mul_zero,add_zero] at lhs
  have rhs : row (blockMask c x h) u=row (blockMask c x h) (coordinate i) := by
    simp only [row_apply,dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    by_cases eq : c j=x
    · rw [read j eq]
    · simp [blockMask,eq]
  rw [rhs,row_coordinate] at lhs
  exact nz (by simpa [blockMask,x] using lhs)

#print axioms clock_fibre_pairing_zero_of_paid_band
#print axioms balanced_clock_support_two_per_fibre
#print axioms short_supported_clock_head_annihilator_zero

end
end RKResearch.Certified.Graded.HeadFiber
