module
public import ERK12BetaElevenReverseFrame
public import ERK12WidthEighteenReverseBand
public import ERK12BetaWeightedWords
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.WeightedNative

open RKResearch Reverse Module Polynomial RKCert.OneEscape
open RKCert.Endpoint RKCert.Endpoint.WeightedClock
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K]

/-- A true weighted-evaluation band of length n+1 cannot be invariant
if more than n+1 distinct active numerical clocks are actually present. -/
theorem beta_weightedBand_clock_escape {s : ℕ} (c h : Fin s→K) (n : ℕ)
    (enough : n+2≤(weightedSites c h).card) :
    ¬ (weightedBand c h (n+1)).map (diag c)≤weightedBand c h (n+1) := by
  intro inv
  have src : weightedEval c h (X^n)∈weightedBand c h (n+1) :=
    mem_weightedBand.mpr ⟨X^n,by rw [degree_X_pow];exact_mod_cast Nat.lt_succ_self n,rfl⟩
  have dst := inv (Submodule.mem_map_of_mem src)
  have advance : diag c (weightedEval c h (X^n))=weightedEval c h (X^(n+1)) := by
    ext i
    simp only [diag_apply,weightedEval_apply,eval_pow,eval_X,pow_succ,eval_mul]
    ac_rfl
  rw [advance] at dst
  obtain ⟨P,deg,e⟩ := mem_weightedBand.mp dst
  have bound : ((X:K[X])^(n+1)-P).degree < ((weightedSites c h).card : WithBot ℕ) := by
    apply (degree_sub_le _ _).trans_lt
    rw [degree_X_pow]
    have pre : (↑(n+1):WithBot ℕ)<(↑(weightedSites c h).card:WithBot ℕ) := by
      exact_mod_cast (show n+1 < (weightedSites c h).card by omega)
    exact max_lt pre (deg.trans pre)
  have z : (X:K[X])^(n+1)-P=0 :=
    eq_zero_of_degree_lt_of_eval_finset_eq_zero (weightedSites c h) bound (by
      intro t ht
      obtain ⟨i,hi,it⟩ := mem_weightedSites.mp ht
      have v := congrFun e i
      rw [weightedEval_apply,weightedEval_apply,it] at v
      rw [eval_sub]
      exact sub_eq_zero.mpr (mul_right_cancel₀ hi v).symm)
  rw [(sub_eq_zero.mp z).symm,degree_X_pow] at deg
  exact (lt_irrefl _) deg

theorem beta_weightedBand_clock_stable_of_few {s : ℕ} (c h : Fin s→K) (n : ℕ)
    (few : (weightedSites c h).card≤n) :
    (weightedBand c h n).map (diag c)≤weightedBand c h n := by
  rw [weightedBand_eq_range c h n few]
  rintro _ ⟨v,hv,rfl⟩
  exact weighted_range_clock c h hv

private theorem beta_reflect_pow_grade {s : ℕ} (A : Matrix (Fin s) (Fin s) K) (g j : ℕ)
    {v : Fin s→K} (hv : v∈treeSpace A g) :
    (diag (reflectedClock A)^j) v∈treeSpace A (g+j) := by
  induction j with
  | zero => simpa only [pow_zero,Nat.add_zero,one_apply_eq_self] using hv
  | succ j ih =>
    rw [pow_succ']
    change diag (reflectedClock A) ((diag (reflectedClock A)^j) v)∈treeSpace A ((g+j)+1)
    exact (reflectedClock_treeSpace A (g+j)) ih

private theorem beta_reflect_pow_pair {s : ℕ} (c h v : Fin s→K) (j : ℕ) :
    row ((diag c^j) h) v=row h ((diag c^j) v) := by
  have d : (diag c)^j=diag (fun i=>(c i)^j) := by
    rw [diag,LinearMap.pow_mulLeft]
    rfl
  rw [d,row_diag]

variable [CharZero K]

/-- The paid weighted first seed gives all its actual clock multiples
on the correct rooted space. n marks cost g+n+1, not g+n+2. -/
theorem beta_first_weightedBand_annih {s m p : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}
    (ho : HasBetaOrder m p A b) (g n : ℕ) (pay : g+n+1≤p) :
    weightedBand (reflectedClock A) (betaSeed A b m 0) n≤annih (treeSpace A g) := by
  rw [ERK12.WidthEighteen.weightedBand_eq_actual_clock_chain]
  apply (clock_chain_le_iff n).mpr
  refine ⟨bot_le,fun j hj=>?_⟩
  apply mem_annih.mpr
  intro v hv
  rw [beta_reflect_pow_pair]
  exact mem_annih.mp (betaSeed_annih ho (g+j) 0 (by omega)) _
    (beta_reflect_pow_grade A g j hv)

section Width
variable {A : Matrix (Fin 16) (Fin 16) K} {b : Fin 16→K} {r : ℕ}
abbrev betaOneH (A : Matrix (Fin 16) (Fin 16) K) (b : Fin 16→K) := betaSeed A b 1 0
abbrev betaOneBand (A : Matrix (Fin 16) (Fin 16) K) (b : Fin 16→K) (n : ℕ) :=
  weightedBand (reflectedClock A) (betaOneH A b) n
abbrev betaOneSites (A : Matrix (Fin 16) (Fin 16) K) (b : Fin 16→K) :=
  weightedSites (reflectedClock A) (betaOneH A b)

/-- Five active labels already identify the actual degree-five
annihilator, independently of the fixed-label subsequent cutoff. -/
theorem beta_one_annih_five_eq_band (ha : ∀ i j,i≤j→A i j=0)
    (ho : HasBetaOrder 1 r A b) (paid : 11≤r) (enough : 5≤(betaOneSites A b).card) :
    annih (treeSpace A 5)=betaOneBand A b 5 := by
  have nr := (beta_one_eleven_width_sixteen_frame ha ho paid).numerical
  have total := finrank_annih (treeSpace A 5)
  rw [Fintype.card_fin,nr] at total
  have ar : finrank K (annih (treeSpace A 5))=5 := by omega
  have wr : finrank K (betaOneBand A b 5)=5 :=
    weightedBand_rank (reflectedClock A) (betaOneH A b) 5 enough
  exact (Submodule.eq_of_le_of_finrank_le
    (beta_first_weightedBand_annih ho 5 5 (by omega)) (by rw [ar,wr])).symm

/-- If the five-mark band is exactly saturated by numerical labels,
the actual E5 is clock-invariant. No such conclusion is made when
the label count is larger. -/
theorem beta_one_fixed_five_clock_stable (ha : ∀ i j,i≤j→A i j=0)
    (ho : HasBetaOrder 1 r A b) (paid : 11≤r) (exactCount : (betaOneSites A b).card=5) :
    (treeSpace A 5).map (diag (reflectedClock A))≤treeSpace A 5 := by
  have eq := beta_one_annih_five_eq_band ha ho paid exactCount.ge
  have st : (annih (treeSpace A 5)).map (diag (reflectedClock A))≤annih (treeSpace A 5) := by
    rw [eq]
    exact beta_weightedBand_clock_stable_of_few _ _ _ exactCount.le
  rw [←annih_annih (treeSpace A 5)]
  exact annih_map_diag (fun _ hv=>st (Submodule.mem_map_of_mem hv))

/-- Every genuine clock advance from E5 through E10 grows by
exactly one in the wider first-seed branch; the dual spaces are
the literal weighted first-seed bands, not a fitted detector. -/
structure BetaOneWideClockSpread (A : Matrix (Fin 16) (Fin 16) K) (b : Fin 16→K) : Prop where
  bank : ∀ j≤5,annih (treeSpace A (5+j))=betaOneBand A b (5-j)
  rank : ∀ j≤5,finrank K (treeSpace A (5+j))=11+j
  advance : ∀ j<5,treeSpace A (5+(j+1))=treeSpace A (5+j) ⊔
      (treeSpace A (5+j)).map (diag (reflectedClock A))

theorem beta_one_wide_clock_spread (ha : ∀ i j,i≤j→A i j=0)
    (ho : HasBetaOrder 1 r A b) (paid : 11≤r) (wide : 6≤(betaOneSites A b).card) :
    BetaOneWideClockSpread A b := by
  have step (j : ℕ) (j5 : j<5)
      (ha₀ : annih (treeSpace A (5+j))=betaOneBand A b (5-j))
      (hr₀ : finrank K (treeSpace A (5+j))=11+j) :
      (annih (treeSpace A (5+(j+1)))=betaOneBand A b (5-(j+1))) ∧
      (finrank K (treeSpace A (5+(j+1)))=11+(j+1)) ∧
      (treeSpace A (5+(j+1))=treeSpace A (5+j) ⊔
        (treeSpace A (5+j)).map (diag (reflectedClock A))) := by
    let V := treeSpace A (5+j)
    let W := treeSpace A (5+(j+1))
    let Y := diag (reflectedClock A)
    let U := V⊔V.map Y
    have noninv : ¬ V.map Y≤V := by
      intro inv
      have de : (annih V).map Y≤annih V :=
        annih_map_diag (fun _ hv => inv (Submodule.mem_map_of_mem hv))
      change (annih (treeSpace A (5+j))).map Y≤annih (treeSpace A (5+j)) at de
      rw [ha₀,show 5-j=(4-j)+1 by omega] at de
      exact beta_weightedBand_clock_escape (reflectedClock A) (betaOneH A b) (4-j)
        (by change (4-j)+2≤(betaOneSites A b).card;omega) de
    have inc : U≤W := sup_le (treeSpace_mono A (by omega))
      (by rintro _ ⟨x,hx,rfl⟩;exact (reflectedClock_treeSpace A (5+j)) hx)
    have lt : V<U := lt_of_le_of_ne le_sup_left
      (fun eq=>noninv ((show V.map Y≤U from le_sup_right).trans eq.ge))
    have extra : finrank K V<finrank K U := Submodule.finrank_lt_finrank_of_lt lt
    have vr : finrank K V=11+j := hr₀
    have ul : 11+(j+1)≤finrank K U := by omega
    have wl : 11+(j+1)≤finrank K W := ul.trans (Submodule.finrank_mono inc)
    have ow : betaOneBand A b (5-(j+1))≤annih W :=
      beta_first_weightedBand_annih ho (5+(j+1)) (5-(j+1)) (by omega)
    have br : finrank K (betaOneBand A b (5-(j+1)))=5-(j+1) :=
      weightedBand_rank _ _ _ (show 5-(j+1)≤(betaOneSites A b).card by omega)
    have up := Submodule.finrank_mono ow
    have d : finrank K W+finrank K (annih W)=16 := by
      simpa only [Fintype.card_fin] using finrank_annih W
    have wr : finrank K W=11+(j+1) := by omega
    have dr : finrank K (annih W)=5-(j+1) := by omega
    exact ⟨(Submodule.eq_of_le_of_finrank_le ow (by rw [dr,br])).symm,wr,
      (Submodule.eq_of_le_of_finrank_le inc (by rw [wr];exact ul)).symm⟩
  have main (j : ℕ) (hj : j≤5) :
      annih (treeSpace A (5+j))=betaOneBand A b (5-j) ∧
        finrank K (treeSpace A (5+j))=11+j := by
    induction j with
    | zero =>
      exact ⟨beta_one_annih_five_eq_band ha ho paid (by omega),
        (beta_one_eleven_width_sixteen_frame ha ho paid).numerical⟩
    | succ j ih =>
      have p := ih (by omega)
      have q := step j (by omega) p.1 p.2
      exact ⟨q.1,q.2.1⟩
  exact ⟨fun j hj=>(main j hj).1,fun j hj=>(main j hj).2,
    fun j hj=>(step j hj (main j (by omega)).1 (main j (by omega)).2).2.2⟩

end Width

#print axioms beta_weightedBand_clock_escape
#print axioms beta_first_weightedBand_annih
#print axioms beta_one_annih_five_eq_band
#print axioms beta_one_fixed_five_clock_stable
#print axioms beta_one_wide_clock_spread

end
end RKResearch.Certified.Graded.WeightedNative
end
