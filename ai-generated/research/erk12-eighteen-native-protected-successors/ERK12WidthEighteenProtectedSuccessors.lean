module
public import ERK12WidthEighteenReverseBand
public import RKCert.ReviewedNative.ERKWeightedNativeMoments
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Module Reverse WeightedNative
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

abbrev penultimate18 : Fin 18 := 16

theorem mat_transpose_last (ha : ∀ i j,i≤j → A i j=0) (w : Fin 18→K) :
    mat A.transpose w (Fin.last 17)=0 := by
  change (∑ j : Fin 18,A j (Fin.last 17)*w j)=0
  exact Finset.sum_eq_zero fun j _=>by rw [ha _ _ (Fin.le_last j),zero_mul]

theorem mat_transpose_penultimate (ha : ∀ i j,i≤j → A i j=0) (w : Fin 18→K) :
    mat A.transpose w penultimate18=A (Fin.last 17) penultimate18*w (Fin.last 17) := by
  change (∑ j : Fin 18,A j penultimate18*w j)=_
  refine Finset.sum_eq_single (Fin.last 17) (fun j _ ne=>?_) (by simp)
  have ne' : j.val≠17 := fun e=>ne (Fin.ext e)
  have h : j≤penultimate18 := by
    change j.val≤16
    have := j.isLt
    omega
  rw [ha _ _ h,zero_mul]

/-- Pointwise actual clock/tap identification after the first adjoint vanishes. -/
theorem mat_transpose_b_eq_reflected (seed : firstSeed A b=0) :
    mat A.transpose b=diag (reflectedClock A) b := by
  have r0 : reflectedStageWeight A b 0=b := by ext i; simp [reflectedStageWeight]
  have r1 : reflectedStageWeight A b 1=diag (reflectedClock A) b := by
    ext i
    simp [reflectedStageWeight,mul_comm]
  change ((0+1:ℕ):K) • mat A.transpose (reflectedStageWeight A b 0) -
    reflectedStageWeight A b (0+1)=0 at seed
  rw [Nat.zero_add,Nat.cast_one,one_smul,r0,r1] at seed
  exact sub_eq_zero.mp seed

variable [CharZero K]

/-- Exactly the external weighted-floor input needed below: shift-one
exactness through tree size eleven is impossible on a strict Fin 16
tableau. This is a consequence of the written weighted floor, not an
axiom of this module. -/
def NoBetaElevenWidthSixteen (K : Type*) [Field K] [CharZero K] : Prop :=
    ∀ (T : Matrix (Fin 16) (Fin 16) K) (w : Fin 16→K),
      (∀ i j,i≤j → T i j=0) → HasBetaOrder 1 11 T w → False

/-- The exceptional tap gives the exact *literal* shift-one prefix.
No weighted width-sixteen exclusion is assumed here. -/
theorem actual_beta_prefix_of_penultimate_zero
    (ha : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (silent : mat A.transpose b penultimate18=0) :
    HasBetaOrder 1 11 (prefixMatrix A (by decide : 16≤18))
      ((mat A.transpose b)∘Fin.castLE (by decide : 16≤18)) := by
  let β := mat A.transpose b
  have paid : HasBetaOrder 1 11 A β := by
    simpa only [pow_one,β] using betaOrder_of_tap (m:=1) (r:=11) ho
      (by decide : 1+11≤12)
  let len : 16≤18 := by decide
  have tail (i : Fin 18) (late : (16 : ℕ) ≤ (i : ℕ)) : β i=0 := by
    by_cases eq : i=Fin.last 17
    · rw [eq]
      exact mat_transpose_last ha b
    · have nv : i.val≠17 := fun e=>eq (Fin.ext e)
      have e : i=penultimate18 := by
        apply Fin.ext
        change (i : ℕ)=16
        have upper : i.val<18 := i.isLt
        omega
      rw [e]
      exact silent
  exact prefix_hasBeta_of_suffix_zero ha paid len tail

/-- Ordinary order twelve forces the real shift-one observation to be
nonzero at the original physical row 17 once the independent
weighted width-sixteen floor is supplied. No pure-rank input is needed. -/
theorem actual_beta_penultimate_nonzero (no16 : NoBetaElevenWidthSixteen K)
    (ha : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) :
    mat A.transpose b penultimate18≠0 := by
  intro silent
  exact no16 _ _ (prefix_strict_lower ha (by decide : 16≤18))
    (actual_beta_prefix_of_penultimate_zero ha ho silent)

/-- All clock, edge and adjoint assertions are on the original
physical Fin 18 tableau, before any elimination or basis change. -/
structure SharpProtectedSuccessors (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K) : Prop where
  first : firstSeed A b=0
  alignment : mat A.transpose b=diag (reflectedClock A) b
  betaPen : mat A.transpose b penultimate18≠0
  lastLive : b (Fin.last 17)≠0
  penLive : b penultimate18≠0
  feeds : A (Fin.last 17) penultimate18≠0
  lastUnit : nodes A (Fin.last 17)=1
  penOffUnit : nodes A penultimate18≠1
  lastAxis : coordinate (K:=K) (Fin.last 17)∈treeSpace A 6
  penH : quadraticSeed A b penultimate18=-(b penultimate18*(reflectedClock A penultimate18)^2)
  penHLive : quadraticSeed A b penultimate18≠0
  lastH : quadraticSeed A b (Fin.last 17)=0

/-- Literal protected successors on the sharp branch when the actual
shift-one row has a genuine penultimate read. -/
theorem actual_sharp_protected_of_beta
    (ha : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=7) (betaPen : mat A.transpose b penultimate18≠0) :
    SharpProtectedSuccessors A b := by
  have feedsBoth : A (Fin.last 17) penultimate18*b (Fin.last 17)≠0 := by
    rw [←mat_transpose_penultimate ha]
    exact betaPen
  have lastLive : b (Fin.last 17)≠0 := (mul_ne_zero_iff.mp feedsBoth).2
  have lastActive : LastActive b (Fin.last 17) :=
    ⟨lastLive,fun i hi=>((not_lt_of_ge (Fin.le_last i)) hi).elim⟩
  obtain ⟨seed,unit,_,_,axis⟩ := actual_great_six_terminal ha ho f6 lastActive
  have align := mat_transpose_b_eq_reflected seed
  have bY : reflectedClock A penultimate18*b penultimate18≠0 := by
    rw [←diag_apply,←align]
    exact betaPen
  have YL : reflectedClock A (Fin.last 17)=0 := by
    change 1-nodes A (Fin.last 17)=0
    rw [unit,sub_self]
  have bpen := (mul_ne_zero_iff.mp bY).2
  have ypen := (mul_ne_zero_iff.mp bY).1
  have off : nodes A penultimate18≠1 := by
    intro pure
    apply ypen
    change 1-nodes A penultimate18=0
    rw [pure,sub_self]
  have hp : quadraticSeed A b penultimate18 =
      -(b penultimate18*(reflectedClock A penultimate18)^2) := by
    rw [quadratic_seed_literal]
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mat_transpose_penultimate ha,diag_apply,
      YL,zero_mul,mul_zero,zero_sub]
    ring
  have hl : quadraticSeed A b (Fin.last 17)=0 := by
    rw [quadratic_seed_literal]
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mat_transpose_last ha,diag_apply,
      YL,zero_mul,mul_zero,sub_self]
  refine ⟨seed,align,betaPen,lastLive,bpen,(mul_ne_zero_iff.mp feedsBoth).1,
    unit,off,axis _ le_rfl,hp,?_,hl⟩
  rw [hp,neg_ne_zero]
  exact mul_ne_zero bpen (pow_ne_zero _ ypen)

/-- Unconditional physical dichotomy: the two protected successors
are real, or the original shift-one output cuts to the literal width
sixteen prefix with all eleven weighted levels intact. -/
theorem actual_sharp_protected_or_beta_prefix
    (ha : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=7) :
    SharpProtectedSuccessors A b ∨
      HasBetaOrder 1 11 (prefixMatrix A (by decide : 16≤18))
        ((mat A.transpose b)∘Fin.castLE (by decide : 16≤18)) := by
  by_cases live : mat A.transpose b penultimate18≠0
  · exact Or.inl (actual_sharp_protected_of_beta ha ho f6 live)
  · exact Or.inr (actual_beta_prefix_of_penultimate_zero ha ho (not_ne_iff.mp live))

/-- The written width-sixteen weighted floor, supplied as a theorem
argument, removes exactly the second branch of the physical dichotomy. -/
theorem actual_sharp_protected_successors (no16 : NoBetaElevenWidthSixteen K)
    (ha : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=7) : SharpProtectedSuccessors A b :=
  actual_sharp_protected_of_beta ha ho f6 (actual_beta_penultimate_nonzero no16 ha ho)

#print axioms actual_beta_prefix_of_penultimate_zero
#print axioms actual_sharp_protected_or_beta_prefix
#print axioms mat_transpose_b_eq_reflected
#print axioms actual_beta_penultimate_nonzero
#print axioms actual_sharp_protected_successors

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
