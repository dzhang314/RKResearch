module
public import RKCert.ReviewedNative.SharedOriginCombination
public import RKCert.ReviewedNative.MidpointInverseSquare
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MidpointExtrapolationTableau
open RKResearch FiniteRootedTree
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {m : ℕ}

abbrev Width (j : Fin m→ℕ) : ℕ := 1+∑ i,2*j i

noncomputable def A (j : Fin m→ℕ) : Matrix (Fin (Width j)) (Fin (Width j)) K :=
  SharedOriginCombination.tableau (fun i=>2*j i) (fun i=>MidpointTableauBridge.A (2*j i))
noncomputable def b (j : Fin m→ℕ) (w : Fin m→K) : Fin (Width j)→K :=
  SharedOriginCombination.output (fun i=>2*j i) (fun i=>w i • MidpointTableauBridge.b (2*j i))

theorem explicit (j : Fin m→ℕ) (a c : Fin (Width j)) (h : a≤c) :
    A (K:=K) j a c=0 :=
  SharedOriginCombination.tableau_explicit _ _ (fun i=>MidpointTableauBridge.explicit _) _ _ h

theorem elementary (j : Fin m→ℕ) (w : Fin m→K) (t : FiniteRootedTree) :
    (t.factorial:K)*(b j w ⬝ᵥ Φ t (A j)) =
      ∑ i, w i*((t.factorial:K)*(MidpointTableauBridge.b (2*j i) ⬝ᵥ Φ t (MidpointTableauBridge.A (2*j i)))) := by
  unfold b A
  rw [SharedOriginCombination.tableau_elementary _ _
      (fun i l=>MidpointTableauBridge.explicit _ _ _ (Fin.zero_le l))]
  simp only [smul_dotProduct,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem hasOrder (hm : 0<m) (j : Fin m→ℕ) (w : Fin m→K) (hj : ∀ i,0<j i)
    (hw : ∀ k<m, ∑ i, w i*(((2*j i:ℕ):K)⁻¹^2)^k=if k=0 then 1 else 0) :
    HasOrder (2*m) (A j) (b j w) := by
  intro t ht
  rw [elementary]
  obtain ⟨q,hq,he⟩ := MidpointInverseSquare.grid_error (K:=K) m hm t (by omega)
  have hh := he j w hj hw
  rw [hq ht,mul_zero,sub_eq_zero] at hh
  exact hh

/-- The exact scalar error law now holds for one explicit tableau of
width one plus the sum of the even substep counts. -/
theorem principal_error (hm : 0<m) (t : FiniteRootedTree) (ht : (t.order:ℕ)≤2*m+1) :
    ∃ q : K, ((t.order:ℕ)≤2*m → q=0) ∧
      ∀ (j : Fin m→ℕ) (w : Fin m→K), (∀ i,0<j i) →
      (∀ k<m, ∑ i, w i*(((2*j i:ℕ):K)⁻¹^2)^k=if k=0 then 1 else 0) →
      (t.factorial:K)*(b j w ⬝ᵥ Φ t (A j))-1 =
        -(∏ i,-(((2*j i:ℕ):K)⁻¹^2))*q := by
  obtain ⟨q,hq,he⟩ := MidpointInverseSquare.grid_error (K:=K) m hm t ht
  refine ⟨q,hq,?_⟩
  intro j w hj hw
  rw [elementary]
  exact he j w hj hw


open Polynomial
theorem moment_weights (x : Fin m→K) (hx : Function.Injective x) :
    ∃ w : Fin m→K, ∀ k<m, ∑ i,w i*x i^k=if k=0 then 1 else 0 := by
  classical
  refine ⟨fun i=>(Lagrange.basis Finset.univ x i).eval 0,?_⟩
  intro k hk
  have hd : ((X:K[X])^k).degree < (Finset.univ : Finset (Fin m)).card := by
    simp [degree_X_pow,hk]
  have h := Lagrange.eq_interpolate (f:=(X:K[X])^k) (s:=Finset.univ) hx.injOn hd
  have he := congrArg (eval 0) h
  simp only [Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X] at he
  simp_rw [mul_comm (x _ ^ k)] at he
  by_cases hk0 : k=0 <;> simp [hk0] at he ⊢ <;> exact he.symm

/-- Distinct positive half-counts automatically give distinct nodes. -/
theorem grid_injective (j : Fin m→ℕ) (hj : Function.Injective j) :
    Function.Injective (fun i=>(((2*j i:ℕ):K)⁻¹)^2) := by
  intro a b h
  have he : (((2*j a:ℕ):K)^2)=(((2*j b:ℕ):K)^2) := by
    simp only [inv_pow] at h
    exact inv_injective h
  have hn : (2*j a)^2=(2*j b)^2 := by exact_mod_cast he
  apply hj
  have hnn : 2*j a=2*j b := by
    exact (Nat.pow_left_inj (by decide : 2≠0)).mp hn
  omega

theorem exists_tableau (hm : 0<m) (j : Fin m→ℕ) (hj : ∀ i,0<j i)
    (hi : Function.Injective j) :
    ∃ M : Matrix (Fin (Width j)) (Fin (Width j)) K, ∃ v : Fin (Width j)→K,
      (∀ a c,a≤c→M a c=0) ∧ HasOrder (2*m) M v := by
  obtain ⟨w,hw⟩:=moment_weights (K:=K) _ (grid_injective (K:=K) j hi)
  exact ⟨A j,b j w,explicit j,hasOrder hm j w hj hw⟩

/-- The common scalar profile extends through order 2m+2.
At the next two grades only one additional invariant, the sum of
the inverse-square nodes, enters. -/
theorem next_error (hm : 0<m) (t : FiniteRootedTree) (ht : (t.order:ℕ)≤2*m+4) :
    ∃ u v : K, ((t.order:ℕ)≤2*m+2 → v=0) ∧
      ((t.order:ℕ)≤2*m → u=0) ∧
      ∀ (j : Fin m→ℕ) (w : Fin m→K), (∀ i,0<j i) →
      (∀ k<m, ∑ i, w i*(((2*j i:ℕ):K)⁻¹^2)^k=if k=0 then 1 else 0) →
      (t.factorial:K)*(b j w ⬝ᵥ Φ t (A j))-1 =
        -(∏ i,-(((2*j i:ℕ):K)⁻¹^2))*
          (u+v*∑ i,(((2*j i:ℕ):K)⁻¹^2)) := by
  obtain ⟨P,hP,h0,hval⟩ := MidpointInverseSquare.tableau_profile (K:=K) t
  refine ⟨P.coeff m,P.coeff (m+1),fun h=>coeff_eq_zero_of_natDegree_lt (by omega),
    fun h=>coeff_eq_zero_of_natDegree_lt (by omega),?_⟩
  intro j w hj hw
  rw [elementary]
  simp_rw [fun i=>hval (j i) (hj i)]
  rw [← h0]
  exact ExtrapolationPrincipalMoment.polynomial_error_next m hm _ _ P (by omega) hw

end RKResearch.Certified.MidpointExtrapolationTableau
