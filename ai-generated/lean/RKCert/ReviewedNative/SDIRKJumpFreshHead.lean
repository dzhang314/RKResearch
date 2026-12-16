module

public import RKCert.ReviewedNative.SDIRKProtectedHeadLift
public import RKCert.ReviewedNative.CausalCopyLocal
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # The actual higher fresh head at an SDIRK depth increase -/

namespace RKResearch.Certified.SDIRKReusableCohorts

open FiniteRootedTree TwoDonorDense TwoOrderMomentTail NewtonTail
  CausalStageMerge ParametricNodalMoments
open scoped Matrix

/-- Common chronological realization of a prepared prefix and its
later decoded receivers. This uses their genuine rooted values and
actual decoder, independent of where the prepared bank came from. -/
theorem exists_paidFreshHead_of_preparedDecoder
    {K : Type*} [Field K] {old prep high q : ℕ}
    {A : Matrix (Fin old) (Fin old) K}
    (γ : K) (y₀ : Fin prep → K) (y₁ : Fin high → K)
    (U₀ : Matrix (Fin prep) (Fin old) K)
    (hprep : ∀ i, clocks (tableau A U₀ (γ • 1)) (Sum.inr i) = y₀ i ∧
      PureAt (tableau A U₀ (γ • 1)) (Sum.inr i) (q+1))
    (E : Matrix (Fin (q+1)) (Fin old ⊕ Fin prep) K)
    (decode : IsDecoder (tableau A U₀ (γ • 1)) q E)
    (den : ∀ m, 0<m → m≤q+1 → (m : K) ≠ 0) :
    ∃ (U : Matrix (Fin (prep+high)) (Fin old) K)
      (B : Matrix (Fin (prep+high)) (Fin (prep+high)) K)
      (C' : StageCohort (tableau A U B) y₁ (q+2)),
      B.IsLowerTriangular ∧ (∀ i, B i i = γ) ∧
      (∀ i, clocks (tableau A U B) (Sum.inr i) =
          Sum.elim y₀ y₁ (finSumFinEquiv.symm i) ∧
        PureAt (tableau A U B) (Sum.inr i) (q+1)) ∧
      ∀ i, C'.stage i = Sum.inr (i.natAdd prep) := by
  let B₀ : Matrix (Fin prep) (Fin prep) K := γ • 1
  let P := tableau A U₀ B₀
  let B₁ : Matrix (Fin high) (Fin high) K := γ • 1
  let U₁ := decodedBaseFeed y₁ B₁ E
  let Q := tableau P U₁ B₁
  let e : (Fin old ⊕ Fin prep) ⊕ Fin high ≃ Fin old ⊕ Fin (prep+high) :=
    (Equiv.sumAssoc (Fin old) (Fin prep) (Fin high)).trans
      (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv)
  let Uf : Matrix (Fin (prep+high)) (Fin old) K := fun i =>
    Sum.elim U₀ (fun j k => U₁ j (Sum.inl k)) (finSumFinEquiv.symm i)
  let Bf := CausalStageMerge.chronological B₀ (fun i j => U₁ i (Sum.inr j)) B₁
  have eOld (i : Fin old) : e (Sum.inl (Sum.inl i)) = Sum.inl i := rfl
  have ePrep (i : Fin prep) : e (Sum.inl (Sum.inr i)) =
      Sum.inr (finSumFinEquiv (Sum.inl i)) := rfl
  have eHigh (i : Fin high) : e (Sum.inr i) = Sum.inr (finSumFinEquiv (Sum.inr i)) := rfl
  have Uread (i : Fin prep ⊕ Fin high) (j : Fin old) :
      Uf (finSumFinEquiv i) j = Sum.elim U₀ (fun h k => U₁ h (Sum.inl k)) i j := by
    unfold Uf
    rw [Equiv.symm_apply_apply]
  have Bread (i j : Fin prep ⊕ Fin high) :
      Bf (finSumFinEquiv i) (finSumFinEquiv j) =
        Matrix.fromBlocks B₀ 0 (fun h k => U₁ h (Sum.inr k)) B₁ i j := by
    unfold Bf CausalStageMerge.chronological shifted
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have same : shifted e Q = tableau A Uf Bf := by
    ext i j
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    simp only [shifted, Equiv.symm_apply_apply]
    rcases i with ((i | i) | i) <;> rcases j with ((j | j) | j)
    · rw [eOld,eOld]; rfl
    · rw [eOld,ePrep]; rfl
    · rw [eOld,eHigh]; rfl
    · rw [ePrep,eOld]
      change U₀ i j = Uf (finSumFinEquiv (Sum.inl i)) j
      exact (Uread (Sum.inl i) j).symm
    · rw [ePrep,ePrep]
      change B₀ i j = Bf (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j))
      exact (Bread (Sum.inl i) (Sum.inl j)).symm
    · rw [ePrep,eHigh]
      change 0 = Bf (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j))
      exact (Bread (Sum.inl i) (Sum.inr j)).symm
    · rw [eHigh,eOld]
      change U₁ i (Sum.inl j) = Uf (finSumFinEquiv (Sum.inr i)) j
      exact (Uread (Sum.inr i) j).symm
    · rw [eHigh,ePrep]
      change U₁ i (Sum.inr j) = Bf (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl j))
      exact (Bread (Sum.inr i) (Sum.inl j)).symm
    · rw [eHigh,eHigh]
      change B₁ i j = Bf (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inr j))
      exact (Bread (Sum.inr i) (Sum.inr j)).symm
  let before : StageCohort P y₀ (q+1) :=
    ⟨⟨Sum.inr,Sum.inr_injective⟩,fun i => (hprep i).1,fun i => (hprep i).2⟩
  let prepared := before.append U₁ B₁
  let made := StageCohort.of_paidDecodedAppend decode B₁ y₁ den
  have clockAll : clocks (shifted e Q) = clocks Q ∘ e.symm := action_shifted e Q 1
  have h0 (i : Fin prep) :
      clocks (tableau A Uf Bf) (Sum.inr (i.castAdd high)) = y₀ i ∧
      PureAt (tableau A Uf Bf) (Sum.inr (i.castAdd high)) (q+1) := by
    rw [← same]
    have spot : e.symm (Sum.inr (i.castAdd high)) = prepared.stage i := by
      rw [← finSumFinEquiv_apply_left,← ePrep,Equiv.symm_apply_apply]
      rfl
    exact ⟨by rw [clockAll, Function.comp_apply, spot, prepared.clock_eq],
      (pure_shifted_iff Q e _ _).mpr (by
        rw [spot]
        exact fun t ht => prepared.pureAt i t (by omega))⟩
  have h1 (i : Fin high) :
      clocks (tableau A Uf Bf) (Sum.inr (i.natAdd prep)) = y₁ i ∧
      PureAt (tableau A Uf Bf) (Sum.inr (i.natAdd prep)) (q+2) := by
    rw [← same]
    have spot : e.symm (Sum.inr (i.natAdd prep)) = made.stage i := by
      rw [← finSumFinEquiv_apply_right,← eHigh,Equiv.symm_apply_apply]
      rfl
    exact ⟨by rw [clockAll, Function.comp_apply, spot, made.clock_eq],
      (pure_shifted_iff Q e _ _).mpr (by
        rw [spot]
        exact made.pureAt i)⟩
  let C' : StageCohort (tableau A Uf Bf) y₁ (q+2) :=
    ⟨⟨fun i => Sum.inr (i.natAdd prep), by
      intro i j h
      apply Fin.ext
      have hh := congrArg Fin.val (Sum.inr.inj h)
      simp only [Fin.val_natAdd] at hh
      omega⟩,fun i => (h1 i).1,fun i => (h1 i).2⟩
  have lower0 : B₀.IsLowerTriangular := by
    change ∀ ⦃i j⦄, i<j → B₀ i j = 0
    intro i j h
    simp [B₀, Matrix.smul_apply, Matrix.one_apply_ne (ne_of_lt h)]
  have lower1 : B₁.IsLowerTriangular := by
    change ∀ ⦃i j⦄, i<j → B₁ i j = 0
    intro i j h
    simp [B₁, Matrix.smul_apply, Matrix.one_apply_ne (ne_of_lt h)]
  refine ⟨Uf,Bf,C',chronological_lower lower0 lower1,chronological_diagonal γ ?_ ?_,?_,fun _ => rfl⟩
  · intro i
    simp [B₀,Matrix.smul_apply]
  · intro i
    simp [B₁,Matrix.smul_apply]
  · intro i
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
    rw [Equiv.symm_apply_apply]
    rcases i with (i | i)
    · exact h0 i
    · exact ⟨(h1 i).1,fun t ht => (h1 i).2 t (by omega)⟩

/-- A genuine depth-increase preparation constructs a later high
cohort on its actual old-plus-prepared prefix. Flattening this prefix
creates the prescribed chronological fresh block, with no extra
degrees of freedom, no virtual samples, and no added rows. -/
theorem StageCohort.exists_paidJumpFreshHead
    {σ K : Type*} [Field K] [DecidableEq σ]
    {old prep high n k grade : ℕ} {A : Matrix (Fin old) (Fin old) K} {b : Fin old → K}
    {x : σ → K} (C : StageCohort A x grade) (positive : 0<k)
    (next : k+1 < n) (height : n+k ≤ grade)
    (hold : HasOrder (2*n-1) A b) (paid : ((2*n-1).factorial : K) ≠ 0)
    (S : Finset σ) (count : S.card = 2*k) (distinct : Set.InjOn x (S : Set σ))
    (gate : MvPolynomial.eval x (sampleGramGate S (n-k-1)) ≠ 0)
    (γ : K) (y₀ : Fin prep → K) (T : Finset (Fin prep)) (freshCount : T.card = 2*(k+1))
    (freshDistinct : Set.InjOn y₀ (T : Set (Fin prep)))
    (freshGate : MvPolynomial.eval y₀ (sampleGramGate T (n-(k+1)-1)) ≠ 0)
    (y₁ : Fin high → K) :
    ∃ (U : Matrix (Fin (prep+high)) (Fin old) K)
      (B : Matrix (Fin (prep+high)) (Fin (prep+high)) K)
      (C' : StageCohort (tableau A U B) y₁ (n+k+2)),
      B.IsLowerTriangular ∧ (∀ i, B i i = γ) ∧
      (∀ i, clocks (tableau A U B) (Sum.inr i) =
          Sum.elim y₀ y₁ (finSumFinEquiv.symm i) ∧
        PureAt (tableau A U B) (Sum.inr i) (n+2)) ∧
      ∀ i, C'.stage i = Sum.inr (i.natAdd prep) := by
  obtain ⟨U₀,hprep,E,decode,_⟩ := C.exists_paidJumpPreparation next height hold paid
    S count distinct gate γ y₀ T freshCount freshDistinct freshGate
  let q := n+(k+1)-1
  have prepRead (i : Fin prep) : clocks (tableau A U₀ (γ • 1)) (Sum.inr i) = y₀ i ∧
      PureAt (tableau A U₀ (γ • 1)) (Sum.inr i) (q+1) :=
    ⟨(hprep i).1,fun t ht => (hprep i).2 t (by dsimp [q] at ht; omega)⟩
  obtain ⟨U,B,born,lower,diag,low,loc⟩ :=
    exists_paidFreshHead_of_preparedDecoder (q:=q) γ y₀ y₁ U₀ prepRead E decode
      (fun m pos hm => natCast_ne_zero_of_paid_factorial paid pos (by dsimp [q] at hm; omega))
  let C' : StageCohort (tableau A U B) y₁ (n+k+2) :=
    ⟨born.stage,born.clock_eq,fun i t ht => born.pureAt i t (by dsimp [q]; omega)⟩
  exact ⟨U,B,C',lower,diag,
    fun i => ⟨(low i).1,fun t ht => (low i).2 t (by dsimp [q]; omega)⟩,loc⟩

/-- A full depth-increase two-order step. The previous high cohort
supplies the base and previous-depth banks; the new actual prep block
supplies the upgraded decoder. The same protected-head fold as the
steady step retains the newly made high cohort in physical chronology. -/
theorem StageCohort.exists_paidJumpCopyLift
    {σ τ ρ K : Type*} [Field K] [DecidableEq σ] [Fintype ρ] [DecidableEq ρ]
    {old prep high n k : ℕ} {A : Matrix (Fin old) (Fin old) K} {b : Fin old → K}
    {x : σ → K} {z : τ → K} (prior : StageCohort A x (n+k)) (copy : StageCohort A z (n+2))
    (select : ρ → τ) (positive : 0<k) (next : k+1 < n)
    (hold : HasOrder (2*n-1) A b) (paid : ((2*n+1).factorial : K) ≠ 0)
    (base deep : Finset σ) (baseCount : base.card = 2) (deepCount : deep.card = 2*k)
    (baseDistinct : Set.InjOn x (base : Set σ)) (deepDistinct : Set.InjOn x (deep : Set σ))
    (baseGate : MvPolynomial.eval x (sampleGramGate base (n-1-1)) ≠ 0)
    (deepGate : MvPolynomial.eval x (sampleGramGate deep (n-k-1)) ≠ 0)
    (γ : K) (diagPaid : γ ≠ 0) (lower : A.IsLowerTriangular) (diag : ∀ i, A i i = γ)
    (w c : (ρ ⊕ Fin (prep+high)) ⊕ Fin (n-1) → K)
    (knots : c ∘ Sum.inr = reflectedSite γ) (nonzero : ∀ i, w (Sum.inr i) ≠ 0)
    (quad : ∀ j : ℕ, j < 2*n+1 → read w c j 1 = 1 / ((j+1 : ℕ) : K))
    (clockCopy : ∀ i, c (Sum.inl (Sum.inl i)) = z (select i))
    (T : Finset (Fin prep)) (prepCount : T.card = 2*(k+1))
    (prepDistinct : Set.InjOn (fun i : Fin prep => c (Sum.inl (Sum.inr (i.castAdd high))))
      (T : Set (Fin prep)))
    (prepGate : MvPolynomial.eval (fun i : Fin prep => c (Sum.inl (Sum.inr (i.castAdd high))))
      (sampleGramGate T (n-(k+1)-1)) ≠ 0) :
    ∃ (A' : Matrix (Fin (old+((prep+high)+(n-1)))) (Fin (old+((prep+high)+(n-1)))) K)
      (b' : Fin (old+((prep+high)+(n-1))) → K)
      (C' : StageCohort A' (fun i : Fin high => c (Sum.inl (Sum.inr (i.natAdd prep)))) (n+k+2)),
      A'.IsLowerTriangular ∧ (∀ i, A' i i = γ) ∧ HasOrder (2*n+1) A' b' ∧
      (∀ i j : Fin old, A' (i.castAdd ((prep+high)+(n-1)))
          (j.castAdd ((prep+high)+(n-1))) = A i j) ∧
      (∀ (i : Fin old) (j : Fin ((prep+high)+(n-1))),
          A' (i.castAdd ((prep+high)+(n-1))) (j.natAdd old) = 0) ∧
      ∀ i, C'.stage i =
        protectedChronologicalEquiv old (prep+high) (n-1) (Sum.inr (Sum.inl (i.natAdd prep))) := by
  have oldPaid : ((2*n-1).factorial : K) ≠ 0 := by
    obtain ⟨j,hj⟩ := Nat.factorial_dvd_factorial (show 2*n-1 ≤ 2*n+1 by omega)
    intro dead
    apply paid
    rw [hj,Nat.cast_mul,dead,zero_mul]
  have den (j : ℕ) (hpos : 0<j) (hj : j≤2*n+1) : (j : K) ≠ 0 :=
    natCast_ne_zero_of_paid_factorial paid hpos hj
  have bank := prior.exists_paidBorrowedDecoder (k:=1) (by omega) (by omega)
    hold oldPaid base baseCount baseDistinct baseGate
  rw [show n+1-1=n by omega] at bank
  obtain ⟨D₀,read₀⟩ := bank
  let y₀ := fun i : Fin prep => c (Sum.inl (Sum.inr (i.castAdd high)))
  let y₁ := fun i : Fin high => c (Sum.inl (Sum.inr (i.natAdd prep)))
  obtain ⟨Uf,F,born,fl,fd,receipt,birthLoc⟩ :=
    prior.exists_paidJumpFreshHead positive next le_rfl hold oldPaid deep deepCount deepDistinct
      deepGate γ y₀ T prepCount prepDistinct prepGate y₁
  have headReceipt (i : Fin (prep+high)) :
      clocks (tableau A Uf F) (Sum.inr i) = c (Sum.inl (Sum.inr i)) ∧
        PureAt (tableau A Uf F) (Sum.inr i) (n+2) := by
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
    have h := receipt (finSumFinEquiv j)
    rw [Equiv.symm_apply_apply] at h
    rcases j with (j | j)
    · exact h
    · exact h
  have enough : HasOrder (2*n+1-2) A b := by
    rwa [show 2*n+1-2=2*n-1 by omega]
  obtain ⟨A',b',C',hl,hd,ho,oldKeep,oldZero,location⟩ :=
    copy.exists_paidReflectedHeadLift (p:=2*n+1) (q:=n) (a:=n-1)
      select le_rfl born enough (by omega) den (by omega) (by omega)
      D₀ read₀ γ diagPaid lower diag fl fd w c knots
      nonzero quad clockCopy headReceipt
  refine ⟨A',b',C',hl,hd,ho,oldKeep,oldZero,fun i => ?_⟩
  rw [location,birthLoc]
  rfl

end RKResearch.Certified.SDIRKReusableCohorts
