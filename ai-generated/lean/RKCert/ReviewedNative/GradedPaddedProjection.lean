module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.PaddedProjection
open Polynomial Matrix
variable {K : Type*} [Field K]

/-- A common finite root kills the padded determinant, including at
leading-degree drops in both rows. -/
theorem common_root {f h : K[X]} {x : K} {m n : ℕ} (a : f.natDegree≤m) (b : h.natDegree≤n)
    (size : m≠0 ∨ n≠0) (fx : f.eval x=0) (hx : h.eval x=0) : f.resultant h m n=0 := by
  obtain ⟨u,v,_,_,e⟩:=exists_mul_add_mul_eq_C_resultant f h a b size
  have t:=congrArg (Polynomial.eval x) e
  simpa [fx,hx] using t.symm

/-- An original Bézout combination and one full leading coefficient
suffice at a test section. The other polynomial may drop degree. -/
theorem section_unit {f h : K[X]} {r : K} {m n : ℕ} (hf : f≠0) (a : f.natDegree=m)
    (b : h.natDegree≤n) (nz : r≠0) (u v : K[X]) (bez : f*u+h*v=C r) : f.resultant h m n≠0 := by
  have cop : IsCoprime f h:=by
    refine ⟨C r⁻¹*u,C r⁻¹*v,?_⟩
    calc
      C r⁻¹*u*f+C r⁻¹*v*h=C r⁻¹*(f*u+h*v):=by ring
      _=1:=by rw [bez,←map_mul,inv_mul_cancel₀ nz,map_one]
  have raw:=resultant_ne_zero f h cop
  rw [←a]
  obtain ⟨k,e⟩:=Nat.exists_eq_add_of_le b
  rw [e,resultant_add_right_deg f h f.natDegree h.natDegree k le_rfl,coeff_natDegree]
  exact mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf)) raw

theorem degree_det {I : Type*} [Fintype I] [DecidableEq I] (M : Matrix I I K[X])
    (b : I→ℕ) (h : ∀i j,(M i j).natDegree≤b j) : M.det.natDegree≤∑j,b j := by
  classical
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro p _
  have t : (∏i,M (p i) i).natDegree≤∑j,b j :=
    (natDegree_prod_le Finset.univ (fun i=>M (p i) i)).trans
      (Finset.sum_le_sum (fun i _=>h (p i) i))
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with a|a
  · simpa only [a,one_smul] using t
  · simpa only [a,Units.neg_smul,one_smul,natDegree_neg] using t

theorem degree_projection {f h : (K[X])[X]} (m n a b : ℕ)
    (lf : ∀k,(f.coeff k).natDegree≤a) (lh : ∀k,(h.coeff k).natDegree≤b) :
    (f.resultant h m n).natDegree≤m*b+n*a := by
  let w : Fin (m+n)→ℕ:=Fin.addCases (fun _=>b) (fun _=>a)
  have d:=degree_det (sylvester f h m n) w (by
    intro i j
    induction j using Fin.addCases with
    | left j=>
      simp only [sylvester,Matrix.of_apply,Fin.addCases_left,w]
      split_ifs
      · exact lh _
      · simp
    | right j=>
      simp only [sylvester,Matrix.of_apply,Fin.addCases_right,w]
      split_ifs
      · exact lf _
      · simp)
  simpa [resultant,w,Fin.sum_univ_add] using d

end RKResearch.Certified.PaddedProjection
