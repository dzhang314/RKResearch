module

public import RKCert.ReviewedNative.ClockDefectPairCounting
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified
open Polynomial
open scoped Polynomial

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

omit [CharZero K] [DecidableEq K] in
private theorem quadratic_graph_impossible
    (l m a d f z : K[X]) (B : K) (hQ : C B*(C B*m-f*l)^2-
      a*(C B*m-f*l)*(f*a-C B*d)-l*(f*a-C B*d)^2≠0)
    (U : l-a*z-C B*z^2=0) (V : m-d*z-f*z^2=0) : False := by
  let r₀ := C B*m-f*l
  let r₁ := f*a-C B*d
  have linear : r₀+r₁*z=0 := by dsimp [r₀,r₁]; linear_combination C B*V-f*U
  apply hQ
  change C B*r₀^2-a*r₀*r₁-l*r₁^2=0
  linear_combination -r₁^2*U+(C B*(r₀-r₁*z)-a*r₁)*linear

/-- Six reflected, nonzero-defect pairs remove the even constant
coefficients from the degree-five relation. If its even part switched
on a defect term, those six pairs would force a graph of solutions
through both curves, contrary to the nonzero projection polynomial. -/
theorem reflected_defect_constant_coefficients_zero
    (S T : Finset (K×K)) (sample : T⊆S) (six : 6≤T.card)
    (l m a d f : K[X]) (B e₀ e₂ f₀ : K)
    (hB : B≠0)
    (hl : l.natDegree≤4) (hm : m.natDegree≤3)
    (ha : a.natDegree≤2) (hd : d.natDegree≤3) (hf : f.natDegree≤1)
    (hQ : C B*(C B*m-f*l)^2-a*(C B*m-f*l)*(f*a-C B*d)-l*(f*a-C B*d)^2≠0)
    (curve : ∀ v∈S, l.eval v.1-a.eval v.1*v.2-B*v.2^2=0)
    (other : ∀ v∈S, m.eval v.1-d.eval v.1*v.2-f.eval v.1*v.2^2=0)
    (reflection : ∀ v∈T, (-v.1,v.2)∈S)
    (nonzero : ∀ v∈T, v.2≠0)
    (traceOdd : ∀ x, m.eval (-x)=-(m.eval x))
    (dEven : ∀ x, d.eval x+d.eval (-x)=2*(e₀+e₂*x^2))
    (fEven : ∀ x, f.eval x+f.eval (-x)=2*f₀) :
    e₀=0 ∧ f₀=0 := by
  have evenCondition (v) (hv : v∈T) : e₀+e₂*v.1^2+f₀*v.2=0 := by
    have v₁ := other v (sample hv)
    have v₂ := other (-v.1,v.2) (reflection v hv)
    change m.eval (-v.1)-d.eval (-v.1)*v.2-f.eval (-v.1)*v.2^2=0 at v₂
    have paired : m.eval v.1+m.eval (-v.1)-(d.eval v.1+d.eval (-v.1))*v.2-
        (f.eval v.1+f.eval (-v.1))*v.2^2=0 := by linear_combination v₁+v₂
    rw [traceOdd,add_neg_cancel,dEven,fEven] at paired
    have e : (2*v.2)*(e₀+e₂*v.1^2+f₀*v.2)=0 := by linear_combination -paired
    exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero (by norm_num) (nonzero v hv))
  let H := C e₀+C e₂*X^2
  have degH : H.natDegree≤2 := by
    dsimp [H]
    exact (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  by_cases fzero : f₀=0
  · refine ⟨?_,fzero⟩
    by_contra eLive
    have nH : H≠0 := by
      intro bad
      have e := congrArg (fun p : K[X] => p.eval 0) bad
      simp [H,eLive] at e
    have atRoot (v) (hv : v∈T) : H.IsRoot v.1 := by
      change H.eval v.1=0
      simpa [H,fzero] using evenCondition v hv
    have pn : H^2≠0 := pow_ne_zero _ nH
    have spent := pair_clock_multiset_le_roots T (H^2) pn
      (quadratic_clock_fibre_le_two T l a hB (fun v hv => curve v (sample hv)))
      (fun v hv => by
        change (H^2).eval v.1=0
        simp [show H.eval v.1=0 from atRoot v hv])
      (fun v hv _ _ _ _ => (le_rootMultiplicity_iff pn).mpr
        (pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr (atRoot v hv)) 2))
    have card := Multiset.card_le_card spent
    rw [Multiset.card_map,←Finset.card_def] at card
    have cap := card_roots' (H^2)
    rw [natDegree_pow] at cap
    omega
  · let z := C (-f₀⁻¹)*H
    have degZ : z.natDegree≤2 := (natDegree_C_mul_le _ _).trans degH
    have zg (v) (hv : v∈T) : z.eval v.1=v.2 := by
      have rel : H.eval v.1+f₀*v.2=0 := by simpa [H] using evenCondition v hv
      have e : H.eval v.1=-(f₀*v.2) := eq_neg_of_add_eq_zero_left rel
      simp only [z,eval_mul,eval_C,e]
      rw [neg_mul_neg,←mul_assoc,inv_mul_cancel₀ fzero,one_mul]
    have cinj : (T : Set (K×K)).InjOn Prod.fst := by
      intro v hv w hw same
      apply Prod.ext same
      have a0 := zg v (show v∈T from hv)
      have a1 := zg w (show w∈T from hw)
      rw [same] at a0
      exact a0.symm.trans a1
    let clocks := T.image Prod.fst
    have sz : 6≤clocks.card := by
      rw [show clocks.card=T.card from Finset.card_image_of_injOn cinj]
      exact six
    let U := l-a*z-C B*z^2
    let V := m-d*z-f*z^2
    have du : U.natDegree≤4 := by
      dsimp [U]
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_sub_le _ _).trans (max_le hl (natDegree_mul_le_of_le ha degZ))
      · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_pow]; omega)
    have dv : V.natDegree≤5 := by
      dsimp [V]
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_sub_le _ _).trans (max_le (hm.trans (by decide))
          (natDegree_mul_le_of_le hd degZ))
      · exact natDegree_mul_le.trans (by rw [natDegree_pow]; omega)
    have uzero := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' U clocks (fun x hx => by
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (show x∈T.image Prod.fst from hx)
        simp only [U,eval_sub,eval_mul,eval_pow,eval_C,zg v hv]
        exact curve v (sample hv)) (by omega)
    have vzero := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' V clocks (fun x hx => by
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (show x∈T.image Prod.fst from hx)
        simp only [V,eval_sub,eval_mul,eval_pow,zg v hv]
        exact other v (sample hv)) (by omega)
    exact (quadratic_graph_impossible l m a d f z B hQ uzero vzero).elim

/-- Ten physical pairs and six reflected pairs force exactly two
midpoint pairs. Only the stated trace polynomials, their degrees and
coprimeness, and observed reflected pairs are needed. -/
theorem two_midpoint_pairs_from_six_reflected
    (S T : Finset (K×K)) (ten : 10≤S.card) (sample : T⊆S) (six : 6≤T.card)
    (l m a d f : K[X]) (B e₀ e₂ f₀ : K)
    (hl : l.natDegree=4) (hm : m.natDegree=3)
    (ha : a.natDegree≤2) (hd : d.natDegree≤3) (hf : f.natDegree≤1)
    (coprime : IsCoprime l m) (squarefree : Squarefree l)
    (curve : ∀ v∈S, l.eval v.1-a.eval v.1*v.2-B*v.2^2=0)
    (other : ∀ v∈S, m.eval v.1-d.eval v.1*v.2-f.eval v.1*v.2^2=0)
    (reflection : ∀ v∈T, (-v.1,v.2)∈S)
    (nonzero : ∀ v∈T, v.2≠0)
    (traceOdd : ∀ x, m.eval (-x)=-(m.eval x))
    (dEven : ∀ x, d.eval x+d.eval (-x)=2*(e₀+e₂*x^2))
    (fEven : ∀ x, f.eval x+f.eval (-x)=2*f₀) :
    (S.filter (fun v => 0=v.1)).card=2 := by
  have ng : B≠0 := by
    intro z
    have affine : ∀ v∈S, l.eval v.1-a.eval v.1*v.2=0 := fun v hv => by simpa [z] using curve v hv
    have fewer := affine_clock_pairs_card_le_nine S l m a d f hl hm.le ha hd hf coprime squarefree
      affine other
    omega
  let r₀ := C B*m-f*l
  let r₁ := f*a-C B*d
  have hQ := quadratic_pair_projection_ne_zero l m a f r₀ r₁ B ng hl hm ha coprime rfl
  obtain ⟨ez,fz⟩ := reflected_defect_constant_coefficients_zero S T sample six l m a d f B e₀ e₂ f₀
    ng hl.le hm.le ha hd hf hQ curve other reflection nonzero traceOdd dEven fEven
  have m0 : m.eval 0=0 := by
    have r := traceOdd 0
    rw [neg_zero] at r
    linear_combination (1/2 : K)*r
  have d0 : d.eval 0=0 := by
    have r : d.eval 0+d.eval 0=0 := by simpa [ez] using dEven 0
    linear_combination (1/2 : K)*r
  have f0 : f.eval 0=0 := by
    have r : f.eval 0+f.eval 0=0 := by simpa [fz] using fEven 0
    linear_combination (1/2 : K)*r
  have r0 : r₀.eval 0=0 := by simp [r₀,m0,f0]
  have r1 : r₁.eval 0=0 := by simp [r₁,d0,f0]
  have linear (v) (hv : v∈S) : r₀.eval v.1+r₁.eval v.1*v.2=0 := by
    simp only [r₀,r₁,eval_sub,eval_mul,eval_C]
    linear_combination B*other v hv-f.eval v.1*curve v hv
  have deg0 : r₀.natDegree≤5 :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (hm.le.trans (by decide : (3:ℕ)≤5)))
      (natDegree_mul_le_of_le hf hl.le))
  have deg1 : r₁.natDegree≤3 :=
    (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le_of_le hf ha)
      ((natDegree_C_mul_le _ _).trans hd))
  have degQ : (C B*r₀^2-a*r₀*r₁-l*r₁^2).natDegree≤10 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_pow]; omega)
      · exact natDegree_mul_le.trans (by
          have h := natDegree_mul_le (p:=a) (q:=r₀)
          omega)
    · exact natDegree_mul_le.trans (by rw [natDegree_pow]; omega)
  exact two_pairs_at_remainder_zero S l a r₀ r₁ B 0 ng hQ (degQ.trans ten) curve linear r0 r1

end RKResearch.Certified
