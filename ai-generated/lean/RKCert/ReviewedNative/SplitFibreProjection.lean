module

public import RKCert.ReviewedNative.NativePencilProjectionLift
public import RKCert.ReviewedNative.GradedPaddedProjection
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section
namespace RKResearch.Certified.Graded.NativePencilProjection
open Polynomial

/-- The supplied linear factors need not be distinct. No reducedness hypothesis
on the second polynomial, and no degree bound on it, is needed. -/
theorem coprime_of_full_split_sections {k I : Type*} [Field k] [Fintype I]
    (f v : k[X]) (c : k) (hc : c≠0) (root : I→k)
    (split : f=C c*∏i,(X-C (root i)))
    (nz : ∀i,v.eval (root i)≠0) : IsCoprime f v := by
  rw [split]
  apply (isCoprime_mul_unit_left_left (Polynomial.isUnit_C.mpr hc.isUnit) _ _).mpr
  apply IsCoprime.prod_left
  intro i _
  apply (Polynomial.irreducible_X_sub_C (root i)).coprime_iff_not_dvd.mpr
  intro divides
  exact nz i (Polynomial.dvd_iff_isRoot.mp divides)

/-- Factorwise modular lifting for two integer bivariate equations. The degree
of the second polynomial is taken at its actual global value. A modular
section may drop that degree arbitrarily; only the first polynomial must
retain its stated opening degree at every residue root. -/
theorem no_common_root_from_split_fibres {K k I : Type*} [Field K] [CharZero K]
    [Field k] [Fintype I] (r : ZPoly) (F N : TPoly) (q : ℤ→+*k)
    (lc : q r.leadingCoeff≠0) (root : I→k) (c : k) (hc : c≠0)
    (split : r.map q=C c*∏i,(X-C (root i)))
    (m : ℕ) (hm : F.natDegree≤m) (pos : m≠0)
    (lead : ∀i,(F.map (eval₂RingHom q (root i))).coeff m≠0)
    (fibres : ∀i,IsCoprime (F.map (eval₂RingHom q (root i))) (N.map (eval₂RingHom q (root i))))
    (g u : K) (r0 : zEval g r=0) (f0 : tEval g u F=0) : tEval g u N≠0 := by
  apply projected_value_ne_zero q r lc F N m N.natDegree hm le_rfl (Or.inl pos) _ g u r0 f0
  apply coprime_of_full_split_sections _ _ c hc root split
  intro i
  let e := eval₂RingHom q (root i)
  have l : (F.map e).coeff m≠0 := lead i
  have nz : F.map e≠0 := fun z=>l (by rw [z,coeff_zero])
  have d : (F.map e).natDegree=m :=
    le_antisymm (natDegree_map_le.trans hm) (le_natDegree_of_ne_zero l)
  obtain ⟨a,b,h⟩ := fibres i
  have v := PaddedProjection.section_unit nz d (natDegree_map_le (p:=N) (f:=e))
    (one_ne_zero : (1:k)≠0) a b (by simpa only [C_1,mul_comm] using h)
  rw [eval_map]
  change e (F.resultant N m N.natDegree)≠0
  rw [←Polynomial.resultant_map_map]
  exact v

end RKResearch.Certified.Graded.NativePencilProjection
