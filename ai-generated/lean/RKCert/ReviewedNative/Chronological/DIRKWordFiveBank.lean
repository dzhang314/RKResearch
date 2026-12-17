module

public import RKCert.ReviewedNative.Chronological.DIRKReflectedSixScan
public import RKCert.ReviewedNative.Chronological.DIRKWordSixDependentBranch
public import RKCert.ReviewedNative.Chronological.DIRKProportionalOpening

import RKCert.ReviewedNative.Chronological.WordRankStep
import RKCert.ReviewedNative.DIRKSeedReduction
import RKCert.ReviewedNative.TwoSeedRank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

public section

namespace RKResearch.Certified.Graded.Chronological

open RKResearch Reverse Module
open scoped BigOperators Matrix

variable {K : Type*} [Field K]

/-- Use only the first three rows of the actual independent five-input
scan. Their primitive taps are its literal triangular entries. -/
private theorem five_centered_chart_impossible {p : ℕ}
    (units : ∀ n : ℕ, 0 < n → n ≤ p → (n : K) ≠ 0) (hp : 6 ≤ p)
    (P : Fin 6 → Fin 5 → K) (B : Fin 5 → Fin 5 → K) (x u w a : Fin 5 → K)
    (ind : LinearIndependent K (fun i (j : Fin 5) => P j.castSucc i))
    (lower : ∀ i j, i < j → B i j = 0) (u0 : u 0 = 1)
    (clock : ∀ i (j : Fin 5), P j.succ i = x i*P j.castSucc i+u i*w j)
    (prim : ∀ i (j : Fin 5), P j.succ i = ((j.val+2 : ℕ) : K)*
      ((∑ l, B i l*P j.castSucc l)+u i*a j))
    (cent : ∀ i (j : Fin 5), ((j.val+2 : ℕ) : K)*
      ((∑ l, B i l*P j.castSucc l)-u i*B 0 0*P j.castSucc 0) =
      x i*P j.castSucc i-x 0*u i*P j.castSucc 0)
    (guard : ∀ i ≠ 0, x i = 0 → x 0*u i ≠ 0)
    (prop : (∀ j : Fin 4, w j.castSucc=0) ∨ ∃ μ : K, ∀ j : Fin 4, a j.castSucc=μ*w j.castSucc)
    (minor : five_clock_delta (fun j : Fin 4 => w j.castSucc) = 0) : False := by
  let r (i j : Fin 5) := P j.castSucc i
  let k (i : Fin 3) : Fin 5 := ⟨i.val,by have := i.isLt; omega⟩
  let pre (i : Fin 2) (j : Fin (i.val+1)) : Fin 3 := ⟨j.val,by have := i.isLt; have := j.isLt; omega⟩
  let tas (i : Fin 2) (j : Fin (i.val+1)) := B (k i.succ) (k (pre i j)) -
    if j=0 then u (k i.succ)*B 0 0 else 0
  let y (i : Fin 2) := x (k i.succ)
  let h (i : Fin 2) := B (k i.succ) (k i.succ)
  let b (i : Fin 2) := u (k i.succ)
  let n (j : Fin 5) : K := ((j.val+2 : ℕ) : K)
  have clock₄ (i : Fin 5) (j : Fin 4) :
      r i j.succ = x i*r i j.castSucc+u i*(r 0 j.succ-x 0*r 0 j.castSucc) := by
    have h₀ : r 0 j.succ = x 0*r 0 j.castSucc+u 0*w j.castSucc := clock 0 j.castSucc
    have hᵢ : r i j.succ = x i*r i j.castSucc+u i*w j.castSucc := clock i j.castSucc
    rw [u0,one_mul] at h₀
    rw [hᵢ,h₀]
    ring
  obtain ⟨noThree,noPair⟩ := centered_paid_zero_runs (m:=3) r B x u ind lower clock₄ cent guard
  have rowInd : LinearIndependent K (r ∘ k) :=
    ind.comp k (fun _ _ eq => Fin.ext (congrArg (fun i : Fin 5 => i.val) eq))
  have zero (i : Fin 2) : y i = 0 → x 0*b i ≠ 0 := by
    exact guard (k i.succ) (by
      intro eq
      have v := congrArg (fun j : Fin 5 => j.val) eq
      change i.val+1=0 at v
      omega)
  have headClock (j : Fin 4) : r 0 j.succ = x 0*r 0 j.castSucc+w j.castSucc := by
    simpa only [r,Fin.castSucc_succ,u0,one_mul] using clock 0 j.castSucc
  have headPrim (j : Fin 4) : r 0 j.succ = n j.castSucc*(B 0 0*r 0 j.castSucc+a j.castSucc) := by
    have eq : (∑ l, B 0 l*r l j.castSucc) = B 0 0*r 0 j.castSucc := by
      rw [Finset.sum_eq_single (0 : Fin 5)]
      · intro l _ ln
        rw [lower 0 l (Fin.pos_iff_ne_zero.mpr ln),zero_mul]
      · simp
    have e : r 0 j.succ = n j.castSucc*((∑ l, B 0 l*r l j.castSucc)+u 0*a j.castSucc) := prim 0 j.castSucc
    rwa [eq,u0,one_mul] at e
  have paid (i : Fin 2) (j : Fin 5) :
      n j*(h i*r (k i.succ) j+∑ l, tas i l*r (k (pre i l)) j) =
        y i*r (k i.succ) j-x 0*b i*r 0 j := by
    fin_cases i
    · have e := cent 1 j
      rw [Fin.sum_univ_succ,Fin.sum_univ_four] at e
      change n j*(B 1 0*r 0 j+(B 1 1*r 1 j+B 1 2*r 2 j+B 1 3*r 3 j+B 1 4*r 4 j)-u 1*B 0 0*r 0 j) =
        x 1*r 1 j-x 0*u 1*r 0 j at e
      simp only [lower 1 2 (by decide),lower 1 3 (by decide),lower 1 4 (by decide),zero_mul,add_zero] at e
      rw [Fin.sum_univ_one]
      change n j*(B 1 1*r 1 j+(B 1 0-u 1*B 0 0)*r 0 j) =
        x 1*r 1 j-x 0*u 1*r 0 j
      linear_combination e
    · have e := cent 2 j
      rw [Fin.sum_univ_succ,Fin.sum_univ_four] at e
      change n j*(B 2 0*r 0 j+(B 2 1*r 1 j+B 2 2*r 2 j+B 2 3*r 3 j+B 2 4*r 4 j)-u 2*B 0 0*r 0 j) =
        x 2*r 2 j-x 0*u 2*r 0 j at e
      simp only [lower 2 3 (by decide),lower 2 4 (by decide),zero_mul,add_zero] at e
      rw [Fin.sum_univ_two]
      change n j*(B 2 2*r 2 j+((B 2 0-u 2*B 0 0)*r 0 j+(B 2 1-0)*r 1 j)) =
        x 2*r 2 j-x 0*u 2*r 0 j
      linear_combination e
  exact no_three_rows_in_paid_proportional_five units hp (r ∘ k) rowInd (x 0) (B 0 0)
    (fun j => w j.castSucc) (fun j => a j.castSucc) y h b tas zero noThree noPair
    headClock headPrim prop minor paid (fun i j => clock₄ (k i.succ) j)

/-- Both physical orientations use this same proof on their reindexed
defect flag: index j is physical grade j+1. -/
private theorem five_scan_grade_six_impossible {s p : ℕ}
    (units : ∀ n : ℕ, 0 < n → n ≤ p → (n : K) ≠ 0) (hp : 6 ≤ p)
    (T : Stages K (s+1) →ₗ[K] Stages K (s+1)) (z : Stages K (s+1))
    (weak : WeakCausal T) (F : ℕ → Submodule K (Stages K (s+1)))
    (mono : Monotone F)
    (advance : ∀ j ≤ 4, F j ≤ F (j+1) ∧ F j ≤ (F (j+1)).comap T ∧
      F j ≤ (F (j+1)).comap (diag z))
    (steps : finrank K (F 2)+1 ≤ finrank K (F 3) ∧
      finrank K (F 3)+1 ≤ finrank K (F 4) ∧ finrank K (F 4)+1 ≤ finrank K (F 5))
    (cap : finrank K (F 5) ≤ finrank K (F 2)+3)
    (f : ℕ → Stages K (s+1)) (clock : ∀ j, f (j+1)=z*f j)
    (seed : ∀ j, ((j+1 : ℕ) : K) • T (f j)-f (j+1) ∈ F j)
    (C : WeakRowCompression (d:=4)
      (fun j => normalize (F 4) (f (j.val+1))) ((normalize (F 4)).comp T)) : False := by
  rcases steps with ⟨s₂,s₃,s₄⟩
  have lowDim : finrank K (F 4) ≤ finrank K (F 2)+2 := by omega
  have adj : finrank K (F 4) ≤ finrank K (F 3)+1 := by omega
  have topDim : finrank K (F 5) ≤ finrank K (F 4)+1 := by omega
  have inverse (j : ℕ) (paid : j+1 ≤ p) :
      T (f j)-(((j+1 : ℕ) : K)⁻¹) • f (j+1) ∈ F j := by
    have eq := (F j).smul_mem (((j+1 : ℕ) : K)⁻¹) (seed j)
    rwa [smul_sub,smul_smul,inv_mul_cancel₀ (units _ (by omega) paid),one_smul] at eq
  have paid (j : Fin 5) : ((j.val+2 : ℕ) : K) • T (f (j.val+1))-f (j.val+2) ∈ F 5 :=
    mono (by have := j.isLt; omega) (seed (j.val+1))
  obtain ⟨u,w,a,u0,clk,prim,center,guard,_⟩ := common_exit_of_paid_scan (m:=3) (F 4) (F 5)
    (advance 4 (by decide)).1 topDim T z (advance 4 (by decide)).2.1 (advance 4 (by decide)).2.2
    (fun j => f (j.val+1)) (f 0) (clock 0) (fun j => clock (j.val+1)) paid units hp C
  let P (j : Fin 6) (i : Fin 5) := normalize (F 4) (f (j.val+1)) (C.label i)
  let x (i : Fin 5) := z (C.label i)
  have headClock (j : Fin 4) : P j.succ.castSucc 0 = x 0*P j.castSucc.castSucc 0+w j.castSucc := by
    simpa only [Fin.castSucc_succ,u0,one_mul] using clk 0 j.castSucc
  have headPrim (j : Fin 4) : P j.succ.castSucc 0 = ((j.val+2 : ℕ) : K)*
      ((∑ l, C.B 0 l*P j.castSucc.castSucc l)+a j.castSucc) := by
    simpa only [P,Fin.castSucc_succ,u0,one_mul,Fin.val_castSucc] using prim 0 j.castSucc
  obtain ⟨prop,minor⟩ := five_head_payment_of_paid_scan T z weak (F 2) (F 3) (F 4) (F 5)
    (advance 2 (by decide)) (advance 3 (by decide)) (advance 4 (by decide)) lowDim adj topDim
    (fun j => f (j.val+1)) (fun j => clock (j.val+1))
    (fun j => mono (by have := j.isLt; omega) (inverse (j.val+1) (by have := j.isLt; omega)))
    (fun j => mono (by have := j.isLt; omega) (inverse (j.val+1) (by have := j.isLt; omega)))
    units (by omega) C (fun j => w j.castSucc) (fun j => a j.castSucc) headClock headPrim
  exact five_centered_chart_impossible units hp P C.B x u w a C.independent C.weak
    u0 clk prim center guard prop minor

/-- Five paid positive clock powers force a cumulative gain of four
from physical grade three to physical grade six, in both orientations.
The reflected grade-three and grade-six indices are two and five. -/
theorem word_grade_six_gain_of_five_inputs {s p : ℕ}
    {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K}
    (ha : Matrix.IsLowerTriangular A) (ho : HasACWordOrder p A b) (hp : 10 ≤ p) :
    finrank K (acWordZeroSpace A 3)+4 ≤ finrank K (acWordZeroSpace A 6) ∧
    finrank K (primitiveBack A b 2)+4 ≤ finrank K (primitiveBack A b 5) := by
  have tri : ∀ i j : Fin (s+1), i.val < j.val+0 → A i j = 0 := fun i j q => ha q
  have gain (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 4) :=
    ho.two_sided_rank_step (e:=0) (k:=1) (d:=2) (n:=n)
      (by decide) tri (by decide) (by decide) (by omega) (by omega) (Or.inl (by omega))
  obtain ⟨f₂,r₂⟩ := gain 2 (by decide) (by decide)
  obtain ⟨f₃,r₃⟩ := gain 3 (by decide) (by decide)
  obtain ⟨f₄,r₄⟩ := gain 4 (by decide) (by decide)
  simp only [Nat.reduceAdd] at f₂ f₃ f₄ r₂ r₃ r₄
  have units (j : ℕ) (pos : 0 < j) (paid : j ≤ p) : (j : K) ≠ 0 :=
    (ho.hasQuadratureOrder.isUnit pos paid).ne_zero
  constructor
  · by_contra bad
    let F (j : ℕ) := acWordZeroSpace A (j+1)
    have weak : WeakCausal (mat A) := by
      intro i v h
      change (A *ᵥ v) i = 0
      rw [lowerTriangular_mulVec_pivot ha i v (fun k hk => h k hk.le),h _ le_rfl,mul_zero]
    have adv (j : ℕ) (paid : j ≤ 4) :
        F j ≤ F (j+1) ∧ F j ≤ (F (j+1)).comap (mat A) ∧ F j ≤ (F (j+1)).comap (diag (nodes A)) :=
      ⟨acWordZeroSpace_mono A (by omega),mat_acWordZeroSpace ho (j+1) (by omega),
        diag_acWordZeroSpace A (j+1)⟩
    obtain ⟨C⟩ := forward_word_positive_scan (q:=4) (g:=5) ha ho (by omega) (by omega)
    have cap : finrank K (F 5) ≤ finrank K (F 2)+3 := by
      change finrank K (acWordZeroSpace A 6) ≤ finrank K (acWordZeroSpace A 3)+3
      omega
    exact five_scan_grade_six_impossible units (by omega) (mat A) (nodes A) weak F
      (fun _ _ le => acWordZeroSpace_mono A (by omega)) adv ⟨f₂,f₃,f₄⟩ cap (fun j => nodes A ^ j)
      (fun j => pow_succ' _ _) (fun j => monomialStageDefect_mem_acWordZeroSpace A j) C
  · by_contra bad
    let ρ := LinearMap.funLeft K K (Fin.rev : Fin (s+1) → Fin (s+1))
    let F (j : ℕ) := (primitiveBack A b j).map ρ
    let T := ρ.comp ((mat A.transpose).comp ρ)
    let x := ρ (reflectedClock A)
    let f (j : ℕ) := ρ (reflectedStageWeight A b j)
    obtain ⟨rank₀,advance,clock,seed,weak,⟨C⟩⟩ :=
      reflected_word_scan_and_transport (q:=4) (g:=4) ha ho (by omega) (by omega)
    have rank (j : ℕ) : finrank K (F j) = finrank K (primitiveBack A b j) := rank₀ j
    have cap : finrank K (F 5) ≤ finrank K (F 2)+3 := by rw [rank 5,rank 2]; omega
    have paid : finrank K (F 2)+1 ≤ finrank K (F 3) ∧
        finrank K (F 3)+1 ≤ finrank K (F 4) ∧ finrank K (F 4)+1 ≤ finrank K (F 5) := by
      rw [rank 2,rank 3,rank 4,rank 5]
      exact ⟨r₂,r₃,r₄⟩
    exact five_scan_grade_six_impossible units (by omega) T x weak F
      (monotone_nat_of_le_succ (fun j => (advance j).1)) (fun j _ => advance j) paid cap f clock seed C


/-- The usual grade-three-to-six gain also holds in the annihilators of
the actual complementary forward word spaces. The grades in the
opposite tests are `p-4` and `p-7`. No weight is divided out, and no
reflected order or endpoint alignment is assumed. -/
theorem word_complementary_grade_three_to_six_gain {s p : ℕ}
    {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K}
    (ha : A.IsLowerTriangular) (ho : HasACWordOrder p A b) (hp : 10 ≤ p) :
    finrank K (annih (acWordSpace A (p-4)))+4 ≤ finrank K (annih (acWordSpace A (p-7))) := by
  -- Only indices 0 through 5 enter the five-clock lemma. Extend by top
  -- outside this interval solely to use its existing total-flag interface.
  let U (j : ℕ) := if j ≤ 5 then annih (acWordSpace A (p-(j+2))) else ⊤
  have form {j : ℕ} (hj : j ≤ 5) : U j = annih (acWordSpace A (p-(j+2))) :=
    by simp [U,hj]
  have mono : Monotone U := by
    intro i j ij
    by_cases j5 : j ≤ 5
    · rw [form (ij.trans j5), form j5]
      exact annih_antitone (acWordSpace_mono A (by omega))
    · simp [U,j5]
  have uA (j : ℕ) (hj : j ≤ 4) : U j ≤ (U (j+1)).comap (mat A.transpose) := by
    rw [form (by omega : j ≤ 5), form (by omega : j+1 ≤ 5)]
    apply Submodule.map_le_iff_le_comap.mp
    apply annih_map_transpose
    rw [← show p-(j+1+2)+1 = p-(j+2) by omega]
    exact mat_acWordSpace A _
  have uC (j : ℕ) (hj : j ≤ 4) : U j ≤ (U (j+1)).comap (diag (reflectedClock A)) := by
    rw [form (by omega : j ≤ 5), form (by omega : j+1 ≤ 5)]
    apply Submodule.map_le_iff_le_comap.mp
    apply annih_map_diag
    rw [← show p-(j+1+2)+1 = p-(j+2) by omega]
    exact one_sub_diag_acWordSpace A _
  have credit (j : ℕ) : reflectedStageRow A b j ∈ U j := by
    by_cases j5 : j ≤ 5
    · rw [form j5]
      have mem : reflectedStageRow A b j ∈ primitiveBack A b j := by
        cases j with
        | zero => exact Submodule.mem_span_singleton_self _
        | succ j =>
          exact adjointFlag_credit (monomialCredit A b) j (monomial_mem_credit j (j+1) le_rfl)
      exact primitiveBack_acWord_annih ho _ j (by omega) mem
    · simp [U,j5]
  have strict (j : ℕ) (low : 2 ≤ j) (high : j ≤ 4) : U j < U (j+1) := by
    refine RKCert.ReviewedNative.RankFlags.strict_of_two_seed_forcing
      (mono (Nat.le_succ j)) (uA j high) (uC j high)
      (mono (by omega : 1 ≤ j+1) (credit 1)) (mono (by omega : 2 ≤ j+1) (credit 2))
      ?_ (reverse_dirk_seeds_force_clock ha)
    intro hv
    rw [form (by omega : j ≤ 5)] at hv
    have one : (1 : Fin (s+1) → K) ∈ acWordSpace A (p-(j+2)) := by
      simpa using Φ_mem_acWordSpace A ACWordTree.leaf (by simp [FiniteRootedTree.order])
    exact reflected_target_ne_zero_of_quadrature ho.hasQuadratureOrder (by omega)
      (mem_annih.mp hv _ one)
  let ρ := LinearMap.funLeft K K (Fin.rev : Fin (s+1) → Fin (s+1))
  let F (j : ℕ) := (U j).map ρ
  let T := ρ.comp ((mat A.transpose).comp ρ)
  let x := ρ (reflectedClock A)
  let h (j : ℕ) := ρ (reflectedStageWeight A b j)
  have inv (v : Stages K (s+1)) : ρ (ρ v) = v := by
    funext i
    change v i.rev.rev = v i
    rw [Fin.rev_rev]
  have comm (v : Stages K (s+1)) : T (ρ v) = ρ (mat A.transpose v) := by
    simp only [T,LinearMap.comp_apply,inv]
  have rank (j : ℕ) : finrank K (F j) = finrank K (U j) :=
    (Submodule.equivMapOfInjective ρ (Function.LeftInverse.injective inv) _).finrank_eq.symm
  have advance (j : ℕ) (j4 : j ≤ 4) :
      F j ≤ F (j+1) ∧ F j ≤ (F (j+1)).comap T ∧ F j ≤ (F (j+1)).comap (diag x) := by
    refine ⟨Submodule.map_mono (mono (Nat.le_succ j)), ?_, ?_⟩
    · rintro _ ⟨v,hv,rfl⟩
      exact ⟨mat A.transpose v, uA j j4 hv, (comm v).symm⟩
    · rintro _ ⟨v,hv,rfl⟩
      exact ⟨diag (reflectedClock A) v, uC j j4 hv, rfl⟩
  have seed (j : ℕ) : ((j+1 : ℕ) : K) • T (h j) - h (j+1) ∈ F j := by
    change ((j+1 : ℕ) : K) • T (ρ (reflectedStageWeight A b j)) -
      ρ (reflectedStageWeight A b (j+1)) ∈ F j
    rw [comm,←map_smul,←map_sub]
    exact Submodule.mem_map_of_mem (credit j)
  have opposite : U 4 ≤ annih (acWordSpace A 4) := by
    rw [form (by decide : 4 ≤ 5)]
    exact annih_antitone (acWordSpace_mono A (by omega))
  obtain ⟨clock,weak,⟨scan⟩⟩ := reflected_positive_scan_of_word_annihilator ha ho
    (by omega : 2*(4+1) ≤ p) opposite
  have step (j : ℕ) (lo : 2 ≤ j) (hi : j ≤ 4) : finrank K (F j)+1 ≤ finrank K (F (j+1)) := by
    rw [rank,rank]
    exact Nat.succ_le_of_lt (Submodule.finrank_lt_finrank_of_lt (strict j lo hi))
  by_contra! failure
  have cap : finrank K (F 5) ≤ finrank K (F 2)+3 := by
    rw [rank,rank,form (by decide : 5 ≤ 5),form (by decide : 2 ≤ 5)]
    simpa only [Nat.reduceAdd] using (Nat.le_of_lt_succ failure)
  exact five_scan_grade_six_impossible
    (fun _ hi le => (ho.hasQuadratureOrder.isUnit hi le).ne_zero) (by omega)
    T x weak F (fun _ _ le => Submodule.map_mono (mono le)) advance
    ⟨step 2 (by decide) (by decide),step 3 (by decide) (by decide),step 4 (by decide) (by decide)⟩
    cap h clock seed scan

end RKResearch.Certified.Graded.Chronological
