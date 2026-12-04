module

public import RKCert.ReviewedNative.ClockPairReflectionGeometry
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified
open Polynomial
open scoped Polynomial
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- Ten distinct pairs attain the degree bound of the quartic/cubic
intersection. If the two equations are reflected into themselves,
there is no room for an extra reflected pair. -/
theorem reflected_quadratic_pairs_of_six
    (S T : Finset (K×K)) (ten : 10≤S.card) (sample : T⊆S) (six : 6≤T.card)
    (l m a d f : K[X]) (B a₁ e₀ e₂ f₀ : K)
    (hl : l.natDegree=4) (hm : m.natDegree=3)
    (ha : a.natDegree≤2) (hd : d.natDegree≤3) (hf : f.natDegree≤1)
    (coprime : IsCoprime l m) (squarefree : Squarefree l)
    (curve : ∀ v∈S, l.eval v.1-a.eval v.1*v.2-B*v.2^2=0)
    (other : ∀ v∈S, m.eval v.1-d.eval v.1*v.2-f.eval v.1*v.2^2=0)
    (reflection : ∀ v∈T, (-v.1,v.2)∈S)
    (nonzero : ∀ v∈T, v.2≠0) (off : ∃ v∈T, v.1≠0)
    (lEven : ∀ x, l.eval (-x)=l.eval x) (mOdd : ∀ x, m.eval (-x)=-(m.eval x))
    (aOdd : ∀ x, a.eval x-a.eval (-x)=2*a₁*x)
    (dEven : ∀ x, d.eval x+d.eval (-x)=2*(e₀+e₂*x^2))
    (fEven : ∀ x, f.eval x+f.eval (-x)=2*f₀) :
    ∀ v∈S, (-v.1,v.2)∈S := by
  have ng : B≠0 := by
    intro z
    have affine : ∀ v∈S, l.eval v.1-a.eval v.1*v.2=0 := fun v hv=>by
      simpa only [z,zero_mul,sub_zero] using curve v hv
    have fewer := affine_clock_pairs_card_le_nine S l m a d f hl hm.le ha hd hf coprime squarefree affine other
    omega
  let r₀ := C B*m-f*l
  let r₁ := f*a-C B*d
  have hQ := quadratic_pair_projection_ne_zero l m a f r₀ r₁ B ng hl hm ha coprime rfl
  obtain ⟨ez,fz⟩ := reflected_defect_constant_coefficients_zero S T sample six l m a d f B e₀ e₂ f₀
    ng hl.le hm.le ha hd hf hQ curve other reflection nonzero mOdd dEven fEven
  obtain ⟨v,hv,hx⟩ := off
  have z := nonzero v hv
  have p := curve v (sample hv)
  have pr := curve (-v.1,v.2) (reflection v hv)
  change l.eval (-v.1)-a.eval (-v.1)*v.2-B*v.2^2=0 at pr
  rw [lEven] at pr
  have ae : v.2*(2*a₁*v.1)=0 := by linear_combination pr-p-v.2*aOdd v.1
  have a0 : a₁=0 := by
    have t := (mul_eq_zero.mp ae).resolve_left z
    exact (mul_eq_zero.mp ((mul_eq_zero.mp t).resolve_right hx)).resolve_left (by norm_num)
  have q := other v (sample hv)
  have qr := other (-v.1,v.2) (reflection v hv)
  change m.eval (-v.1)-d.eval (-v.1)*v.2-f.eval (-v.1)*v.2^2=0 at qr
  have de : (d.eval v.1+d.eval (-v.1))*v.2+(f.eval v.1+f.eval (-v.1))*v.2^2=0 := by
    rw [mOdd] at qr
    linear_combination -q-qr
  rw [dEven,fEven,ez,fz,zero_add,mul_zero,zero_mul,add_zero] at de
  have e0 : e₂=0 := by
    have t := (mul_eq_zero.mp de).resolve_right z
    have u := (mul_eq_zero.mp t).resolve_left (by norm_num : (2:K)≠0)
    exact (mul_eq_zero.mp u).resolve_right (pow_ne_zero 2 hx)
  have reflectedCurve (w : K×K) (hw : w∈S) :
      l.eval (-w.1)-a.eval (-w.1)*w.2-B*w.2^2=0 := by
    have ae : a.eval w.1=a.eval (-w.1) := sub_eq_zero.mp (by
      simpa only [a0,mul_zero,zero_mul] using aOdd w.1)
    rw [lEven,←ae]
    exact curve w hw
  have reflectedOther (w : K×K) (hw : w∈S) :
      m.eval (-w.1)-d.eval (-w.1)*w.2-f.eval (-w.1)*w.2^2=0 := by
    have de := dEven w.1
    have fe := fEven w.1
    simp only [ez,e0,fz,mul_zero,zero_mul,add_zero] at de fe
    rw [mOdd]
    linear_combination -other w hw-w.2*de-w.2^2*fe
  have degree0 : r₀.natDegree≤5 :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (hm.le.trans (by decide : (3:ℕ)≤5)))
      (natDegree_mul_le_of_le hf hl.le))
  have degree1 : r₁.natDegree≤3 :=
    (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le_of_le hf ha)
      ((natDegree_C_mul_le _ _).trans hd))
  have degreeQ : (C B*r₀^2-a*r₀*r₁-l*r₁^2).natDegree≤10 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_pow]; omega)
      · exact natDegree_mul_le.trans (by
          have h := natDegree_mul_le (p:=a) (q:=r₀)
          omega)
    · exact natDegree_mul_le.trans (by rw [natDegree_pow]; omega)
  intro w hw
  by_contra missing
  let S' := insert (-w.1,w.2) S
  have added : S'.card=S.card+1 := Finset.card_insert_of_notMem missing
  have eq1 (x) (hx : x∈S') : l.eval x.1-a.eval x.1*x.2-B*x.2^2=0 := by
    obtain rfl|h := Finset.mem_insert.mp hx
    · exact reflectedCurve w hw
    · exact curve x h
  have eq2 (x) (hx : x∈S') : m.eval x.1-d.eval x.1*x.2-f.eval x.1*x.2^2=0 := by
    obtain rfl|h := Finset.mem_insert.mp hx
    · exact reflectedOther w hw
    · exact other x h
  have linear (x) (hx : x∈S') : r₀.eval x.1+r₁.eval x.1*x.2=0 := by
    simp only [r₀,r₁,eval_sub,eval_mul,eval_C]
    linear_combination B*eq2 x hx-f.eval x.1*eq1 x hx
  have e := Multiset.card_le_card (quadratic_clock_projection S' l a r₀ r₁ B ng hQ eq1 linear)
  rw [Multiset.card_map,←Finset.card_def,added] at e
  have cap := (card_roots' _).trans degreeQ
  omega

end RKResearch.Certified
