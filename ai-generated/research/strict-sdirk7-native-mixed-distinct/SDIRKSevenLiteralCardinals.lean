module
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

@[expose] public section

/-! # Literal quadrature and quadratic seed numerators for eight sites -/
namespace RKResearch.Certified.SDIRKSeven.Anchored

open Polynomial
open scoped BigOperators

noncomputable section

variable {K : Type*} [Field K]

def cardinalPoly (x : Fin 8 → K) (i : Fin 8) : K[X] :=
  Lagrange.nodal (Finset.univ.erase i) x

def cardinalDen (x : Fin 8 → K) (i : Fin 8) : K := (cardinalPoly x i).eval (x i)

theorem cardinalDen_ne_zero (x : Fin 8 → K) (hx : Function.Injective x) (i : Fin 8) :
    cardinalDen x i≠0 := by
  apply Lagrange.eval_nodal_not_at_node
  intro j hj h
  have hne := (Finset.mem_erase.mp hj).1
  exact hne (hx h.symm)

private lemma cardinalPoly_degree (x : Fin 8 → K) (i : Fin 8) :
    (cardinalPoly x i).degree=7 := by
  simp [cardinalPoly,Finset.card_erase_of_mem (Finset.mem_univ i)]

private lemma cardinalPoly_monic (x : Fin 8 → K) (i : Fin 8) : (cardinalPoly x i).Monic :=
  Lagrange.nodal_monic

/-- A paid degree-six rule on eight literal stages has precisely one common
free cardinal moment. The formula itself does not divide by a weight or
assume distinctness. -/
theorem literal_common_quadrature_moment
    (x b : Fin 8 → K) (M : K[X] →ₗ[K] K)
    (paid : ∀ F : K[X], F.degree<7 → (∑ i : Fin 8,b i*F.eval (x i))=M F) :
    ∃ lam : K, ∀ i, b i*cardinalDen x i=M (cardinalPoly x i)+lam := by
  let lam : K := (∑ i : Fin 8,b i*(x i)^7)-M (X^7)
  refine ⟨lam,?_⟩
  intro i
  have heq : (cardinalPoly x i).degree=(X^7 : K[X]).degree := by
    simp [cardinalPoly_degree]
  have hc : (cardinalPoly x i).leadingCoeff=(X^7 : K[X]).leadingCoeff :=
    (cardinalPoly_monic x i).leadingCoeff.trans (monic_X_pow (R:=K) 7).leadingCoeff.symm
  have hsmall := degree_sub_lt_left heq (cardinalPoly_monic x i).ne_zero hc
  rw [cardinalPoly_degree] at hsmall
  have e := paid (cardinalPoly x i-X^7) hsmall
  simp only [eval_sub,eval_pow,eval_X,mul_sub,Finset.sum_sub_distrib,map_sub] at e
  have s : (∑ j : Fin 8,b j*(cardinalPoly x i).eval (x j))=b i*cardinalDen x i := by
    unfold cardinalDen
    apply Finset.sum_eq_single i
    · intro j _ ji
      have ev : (cardinalPoly x i).eval (x j)=0 := by
        exact Lagrange.eval_nodal_at_node (by simp [ji])
      rw [ev,mul_zero]
    · simp
  rw [s] at e
  unfold lam
  linear_combination e

set_option maxHeartbeats 1800000 in
/-- On eight distinct literal sites, the five actual zero moments give a
genuine quadratic numerator, not a free eight-entry fit. -/
theorem literal_quadratic_seed_numerator
    (x μ : Fin 8 → K) (hx : Function.Injective x)
    (zeroMom : ∀ j : ℕ, j<5 → (∑ i : Fin 8,μ i*(x i)^j)=0) :
    ∃ p : K[X], p.degree<3 ∧ ∀ i, p.eval (x i)=μ i*cardinalDen x i := by
  classical
  let p : K[X] := Lagrange.interpolate Finset.univ x (fun i => μ i*cardinalDen x i)
  have hv : Set.InjOn x (Finset.univ : Finset (Fin 8)) := hx.injOn
  have hread (i : Fin 8) : p.eval (x i)=μ i*cardinalDen x i :=
    Lagrange.eval_interpolate_at_node (fun i => μ i*cardinalDen x i) hv (Finset.mem_univ i)
  have hp : p.degree<8 := by simpa [p] using
    (Lagrange.degree_interpolate_lt (r:=fun i => μ i*cardinalDen x i) hv)
  refine ⟨p,?_,hread⟩
  have steps (j : ℕ) : j≤5 → p.degree<((8-j:ℕ):WithBot ℕ) := by
    induction j with
    | zero => intro _; simpa using hp
    | succ j ih =>
      intro hj
      have h5 : j<5 := by omega
      have pd := ih (by omega : j≤5)
      have qd : (p*X^j).degree < ((Finset.univ : Finset (Fin 8)).card : WithBot ℕ) := by
        simp only [Finset.card_univ,Fintype.card_fin]
        by_cases pz : p=0
        · rw [pz,zero_mul,degree_zero]
          exact WithBot.bot_lt_coe 8
        have pl := (natDegree_lt_iff_degree_lt pz).mpr pd
        have dm : (p*X^j).natDegree≤p.natDegree+j := by
          simpa using (natDegree_mul_le (p:=p) (q:=X^j))
        have dl : (p*X^j).natDegree<8 := by omega
        have emb : ((p*X^j).natDegree:WithBot ℕ)<(8:WithBot ℕ) := by exact_mod_cast dl
        exact lt_of_le_of_lt (degree_le_natDegree (p:=p*X^j)) emb
      have coeff := Lagrange.coeff_eq_sum hv qd
      simp only [Finset.card_univ,Fintype.card_fin] at coeff
      rw [show 8-1=7 by decide,coeff_mul_X_pow',ite_eq_left (by omega : j≤7)] at coeff
      have topzero : p.coeff (7-j)=0 := by
        rw [coeff, ← zeroMom j h5]
        apply Finset.sum_congr rfl
        intro i _
        rw [eval_mul,eval_pow,eval_X,hread]
        have dn := cardinalDen_ne_zero x hx i
        have dd : (∏ k ∈ (Finset.univ : Finset (Fin 8)).erase i,(x i-x k))=cardinalDen x i := by
          unfold cardinalDen cardinalPoly
          rw [Lagrange.eval_nodal]
        rw [dd,mul_right_comm,mul_div_cancel_right₀ (μ i*(x i)^j) dn]
      apply (degree_lt_iff_coeff_zero p (8-(j+1))).mpr
      intro n hn
      by_cases h : n=7-j
      · rwa [h]
      · exact (degree_lt_iff_coeff_zero p (8-j)).mp pd n (by omega)
  exact steps 5 (by decide)

/-- Apply any linear functional to a paid distinct-site interpolation,
without asking for its value on a higher-degree cardinal. This is the
four-node pushed-moment bridge when the node type is Fin 4. -/
theorem literal_cardinal_functional {ι : Type*} [DecidableEq ι] [Fintype ι]
    (x : ι → K) (hx : Function.Injective x) (M : K[X] →ₗ[K] K)
    (p : K[X]) (hp : p.degree < ((Finset.univ : Finset ι).card : WithBot ℕ)) :
    M p=∑ i : ι, p.eval (x i)*M (Lagrange.basis Finset.univ x i) := by
  have h := Lagrange.eq_interpolate (s:=Finset.univ) (v:=x) hx.injOn hp
  nth_rewrite 1 [h]
  rw [Lagrange.interpolate_apply,map_sum]
  simp only [C_mul',map_smul,smul_eq_mul]

/-- The seven paid power moments suffice for the polynomial hypothesis of
literal_common_quadrature_moment. M may be any adopted moment functional. -/
theorem literal_degree_six_of_powers
    (x b : Fin 8 → K) (M : K[X] →ₗ[K] K)
    (paid : ∀ j : ℕ, j<7 → (∑ i : Fin 8,b i*(x i)^j)=M (X^j))
    (F : K[X]) (hF : F.degree<7) :
    (∑ i : Fin 8,b i*F.eval (x i))=M F := by
  let row : K[X] →ₗ[K] K := ∑ i : Fin 8, b i • leval (x i)
  have row_apply (P : K[X]) : row P=∑ i : Fin 8,b i*P.eval (x i) := by
    simp [row,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,leval]
  rw [← row_apply F]
  have d : F.natDegree<7 := by
    by_cases h : F=0
    · simp [h]
    exact (natDegree_lt_iff_degree_lt h).mpr hF
  rw [as_sum_range_C_mul_X_pow' F d,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [C_mul',map_smul,map_smul,row_apply]
  simp only [eval_pow,eval_X]
  rw [paid j (Finset.mem_range.mp hj)]

/-- Converts the actual polynomial numerator to a true three-coefficient
representation for the anchored bank identities. -/
theorem quadratic_eval_coeffs (p : K[X]) (hp : p.degree<3) (u : K) :
    p.eval u=p.coeff 0+p.coeff 1*u+p.coeff 2*u^2 := by
  have d : p.natDegree<3 := by
    by_cases z : p=0
    · simp [z]
    exact (natDegree_lt_iff_degree_lt z).mpr hp
  nth_rewrite 1 [as_sum_range_C_mul_X_pow' p d]
  simp [Finset.sum_range_succ]

#print axioms literal_common_quadrature_moment
#print axioms literal_quadratic_seed_numerator
#print axioms literal_cardinal_functional
#print axioms literal_degree_six_of_powers
#print axioms quadratic_eval_coeffs

end
end RKResearch.Certified.SDIRKSeven.Anchored
end
