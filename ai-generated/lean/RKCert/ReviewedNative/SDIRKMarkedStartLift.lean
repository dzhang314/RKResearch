module

public import RKCert.ReviewedNative.SDIRKExactSeedLifts
public import RKCert.ReviewedNative.SDIRKJumpFreshHead
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # The first genuine marked cohort needs no prior pure donor -/

namespace RKResearch.Certified.SDIRKReusableCohorts

open TwoDonorDense TwoOrderMomentTail NewtonTail ParametricNodalMoments
open scoped Matrix

/-- From a donor-free old order-(2n−1) method, the Hilbert decoder
earns two actual grade-(n+1) preparatory rows. Their paid mixed bank
earns a high cohort of grade n+2. The reflected completion preserves
both the actual head and the older stage block, with no virtual copies. -/
theorem exists_paidFirstMarkedHeadLift
    {K : Type*} [Field K] {old n high : ℕ}
    {A : Matrix (Fin old) (Fin old) K} {b : Fin old → K}
    (room : 2≤n) (hold : HasOrder (2*n-1) A b)
    (paid : ((2*n+1).factorial : K) ≠ 0)
    (γ : K) (diagPaid : γ ≠ 0) (lower : A.IsLowerTriangular) (diag : ∀ i, A i i = γ)
    (w c : (Empty ⊕ Fin (2+high)) ⊕ Fin n → K)
    (knots : c ∘ Sum.inr = reflectedSite γ) (nonzero : ∀ i, w (Sum.inr i) ≠ 0)
    (quad : ∀ j : ℕ, j < 2*n+1 → TwoOrderMomentTail.read w c j 1 = 1 / ((j+1 : ℕ) : K))
    (prepDistinct : Function.Injective (fun i : Fin 2 => c (Sum.inl (Sum.inr (i.castAdd high)))))
    (prepGate : MvPolynomial.eval (fun i : Fin 2 => c (Sum.inl (Sum.inr (i.castAdd high))))
      (sampleGramGate Finset.univ (n-1-1)) ≠ 0) :
    ∃ (A' : Matrix (Fin (old+((2+high)+n))) (Fin (old+((2+high)+n))) K)
      (b' : Fin (old+((2+high)+n)) → K)
      (C' : StageCohort A' (fun i : Fin high => c (Sum.inl (Sum.inr (i.natAdd 2)))) (n+2)),
      A'.IsLowerTriangular ∧ (∀ i, A' i i = γ) ∧ HasOrder (2*n+1) A' b' ∧
      (∀ i j : Fin old, A' (i.castAdd ((2+high)+n)) (j.castAdd ((2+high)+n)) = A i j) ∧
      (∀ (i : Fin old) (j : Fin ((2+high)+n)),
        A' (i.castAdd ((2+high)+n)) (j.natAdd old) = 0) ∧
      ∀ i, C'.stage i =
        protectedChronologicalEquiv old (2+high) n (Sum.inr (Sum.inl (i.natAdd 2))) := by
  have oldPaid : ((2*n-1).factorial : K) ≠ 0 := by
    obtain ⟨j,hj⟩ := Nat.factorial_dvd_factorial (show 2*n-1≤2*n+1 by omega)
    intro dead
    apply paid
    rw [hj,Nat.cast_mul,dead,zero_mul]
  have den (j : ℕ) (pos : 0<j) (cap : j≤2*n+1) : (j : K) ≠ 0 :=
    natCast_ne_zero_of_paid_factorial paid pos cap
  have hsize : 2*(n-1)+1 = 2*n-1 := by omega
  have oldOrder : HasOrder (2*(n-1)+1) A b := hsize.symm ▸ hold
  have oldDen : ((2*(n-1)+1).factorial : K) ≠ 0 := by simpa only [hsize] using oldPaid
  obtain ⟨D₀,read₀⟩ := exists_paidHilbertDecoder oldOrder oldDen
  let y₀ := fun i : Fin 2 => c (Sum.inl (Sum.inr (i.castAdd high)))
  let y₁ := fun i : Fin high => c (Sum.inl (Sum.inr (i.natAdd 2)))
  let F₀ : Matrix (Fin 2) (Fin 2) K := γ • 1
  let U₀ := decodedBaseFeed y₀ F₀ D₀
  let prep := StageCohort.of_paidDecodedAppend read₀ F₀ y₀ (fun m pos hm => den m pos (by omega))
  have bank := prep.exists_paidPreparedDecoder (n:=n) (k:=1) (by omega) (by omega)
    hold oldPaid Finset.univ (by simp) prepDistinct.injOn prepGate
  rw [show n+1-1=n by omega] at bank
  obtain ⟨E,decode,_⟩ := bank
  have prepReceipt (i : Fin 2) : clocks (tableau A U₀ (γ • 1)) (Sum.inr i) = y₀ i ∧
      PureAt (tableau A U₀ (γ • 1)) (Sum.inr i) (n+1) :=
    ⟨prep.clock_eq i,fun t ht => prep.pureAt i t (by omega)⟩
  obtain ⟨Uf,F,born,fl,fd,receipt,birthLoc⟩ :=
    exists_paidFreshHead_of_preparedDecoder (q:=n) γ y₀ y₁ U₀ prepReceipt E decode
      (fun m pos hm => den m pos (by omega))
  have headReceipt (i : Fin (2+high)) :
      clocks (tableau A Uf F) (Sum.inr i) = c (Sum.inl (Sum.inr i)) ∧
        PureAt (tableau A Uf F) (Sum.inr i) (n-1+2) := by
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
    have h := receipt (finSumFinEquiv j)
    rw [Equiv.symm_apply_apply] at h
    rcases j with (j | j)
    · exact ⟨h.1,fun t ht => h.2 t (by omega)⟩
    · exact ⟨h.1,fun t ht => h.2 t (by omega)⟩
  let copy : StageCohort A (fun i : Empty => (i.elim : K)) (n-1+2) :=
    ⟨⟨Empty.elim,fun i => i.elim⟩,fun i => i.elim,fun i => i.elim⟩
  have enough : HasOrder (2*n+1-2) A b := by
    rwa [show 2*n+1-2=2*n-1 by omega]
  obtain ⟨A',b',C',hl,hd,ho,old,oldZero,loc⟩ :=
    copy.exists_paidReflectedHeadLift (p:=2*n+1) (q:=n-1) (a:=n)
      id le_rfl born enough (by omega) den (by omega) (by omega)
      D₀ read₀ γ diagPaid lower diag fl fd w c knots nonzero quad (fun i => i.elim) headReceipt
  refine ⟨A',b',C',hl,hd,ho,old,oldZero,fun i => ?_⟩
  rw [loc,birthLoc]
  rfl

end RKResearch.Certified.SDIRKReusableCohorts
