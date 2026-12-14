module

public import RKCert.ReviewedNative.ERK8PaidNodalGain
public import RKCert.ReviewedNative.GradedProducts
public import RKCert.ReviewedNative.WeightedClockBand
public import RKCert.ReviewedNative.ClockBlockDetection
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! The dirty source band stays on original stages. Interpolating the inverse
defect amplitude identifies its mask with unlumped polynomial input. The lower
rank is the existing causal Hermite gain from the zero subspace; the upper
rank charges a vanishing graded band inside the same map's kernel. -/
namespace RKResearch.Certified.Graded.CleanDirty

open RKResearch Module Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open scoped Classical

noncomputable section

variable {K : Type*} [Field K] {s p g h : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b w : Fin s → K}

/-- A physical clean receiver is a zero coordinate of the given pure head. -/
def cleanMask (w : Fin s → K) : Fin s → K :=
  fun i => if w i = 0 then 1 else 0

/-- The full dirty input band, with one dimension per effective dirty label
and the original nonzero amplitudes retained on each fibre. -/
abbrev dirtyRoom (A : Matrix (Fin s) (Fin s) K) (w : Fin s → K) :=
  (weightedEval (nodes A) w).range

/-- Actual taps from the dirty input band, read only at clean receivers. -/
abbrev cleanTap (A : Matrix (Fin s) (Fin s) K) (w : Fin s → K) :
    dirtyRoom A w →ₗ[K] (Fin s → K) :=
  ((diag (cleanMask w)).comp (mat A)).comp (dirtyRoom A w).subtype

/-- Clean receivers need Hermite rank, whereas paid advances of the
dirty head spend kernel rank. The primitive membership is the existing
local grade payment, not a rank or distinct-clock assumption. -/
theorem rank_bounds (ho : HasOrder p A b) (strict : ∀ i j, i ≤ j → A i j = 0)
    (wh : w ∈ zeroSpace A g) (pay : h ≤ p)
    (vanish : ∀ i, w i = 0 → ∀ x ∈ zeroSpace A h, x i = 0)
    (uniform : ∀ i j, w i ≠ 0 → w j ≠ 0 → nodes A i = nodes A j → w i = w j)
    (primitive_paid : ∀ P : K[X], P.natDegree + 1 ≤ h →
      mat A (evalNodes A P) - evalNodes A (primitive P) ∈ zeroSpace A h) :
    let m := (weightedSites (nodes A) w).card
    min ((weightedSites (nodes A) (cleanMask w)).erase 0).card (h/2) ≤
      finrank K (cleanTap A w).range ∧
    finrank K (cleanTap A w).range ≤ m - min m (h-g) := by
  classical
  let c := nodes A
  let v := cleanMask w
  let D := dirtyRoom A w
  let N := (diag v).comp (mat A)
  let T := cleanTap A w
  let S := weightedSites c w
  let m := S.card
  let r := min ((weightedSites c v).erase 0).card (h/2)
  let k := min m (h-g)
  change r ≤ finrank K T.range ∧ finrank K T.range ≤ m-k
  have kill {x : Fin s → K} (hx : x ∈ zeroSpace A h) : diag v x = 0 := by
    funext i
    by_cases hi : w i = 0
    · simp [v,cleanMask,hi,vanish i hi x hx]
    · simp [v,cleanMask,hi]
  have dimD : finrank K D = m := by
    change finrank K ((weightedEval c w).range) = m
    rw [← weightedBand_eq_range c w m (by rfl)]
    exact weightedBand_rank c w m (by rfl)
  constructor
  · have pick (z : S) : ∃ i, w i ≠ 0 ∧ c i = z.val :=
      mem_weightedSites.mp z.property
    choose j hj hclock using pick
    let f (z : K) : K := if hz : z ∈ S then (w (j ⟨z,hz⟩))⁻¹ else 0
    let I := Lagrange.interpolate S id f
    have invRead (i : Fin s) (hi : w i ≠ 0) : I.eval (c i) = (w i)⁻¹ := by
      have hz : c i ∈ S := mem_weightedSites.mpr ⟨i,hi,rfl⟩
      have e : I.eval (c i) = f (c i) :=
        Lagrange.eval_interpolate_at_node f (Set.injOn_id _) hz
      rw [e,show f (c i) = (w (j ⟨c i,hz⟩))⁻¹ by simp only [f,dite_eq_left hz]]
      rw [uniform _ i (hj _) hi (hclock _)]
    have split (P : K[X]) :
        evalNodes A P = weightedEval c v P + weightedEval c w (P*I) := by
      funext i
      simp only [evalNodes_apply,Pi.add_apply,weightedEval_apply,eval_mul]
      change P.eval (c i) = P.eval (c i) * v i + (P.eval (c i) * I.eval (c i)) * w i
      by_cases hi : w i = 0
      · simp [v,cleanMask,hi]
      · rw [show v i=0 by simp [v,cleanMask,hi],mul_zero,zero_add,
          invRead i hi,mul_assoc,inv_mul_cancel₀ hi,mul_one]
    have read (P : K[X]) : diag v (evalNodes A P) = weightedEval c v P := by
      funext i
      simp [weightedEval_apply,c,mul_comm]
    have nc : StrictlyCausal N := by
      intro i x y agree
      have z := causal_mat strict i (x-y) (fun j hj => sub_eq_zero.mpr (agree j hj))
      have same : mat A x i = mat A y i := by
        simpa only [map_sub,Pi.sub_apply,sub_eq_zero] using z
      change v i * mat A x i = v i * mat A y i
      rw [same]
    have covered : r ≤ (failedNodes c v (⊥ : Submodule K (Fin s → K)) s).card := by
      have incl : (weightedSites c v).erase 0 ⊆
          failedNodes c v (⊥ : Submodule K (Fin s → K)) s := by
        intro z hz
        obtain ⟨i,vi,hi⟩ := mem_weightedSites.mp (Finset.mem_of_mem_erase hz)
        refine mem_failedNodes.mpr ⟨(Finset.mem_erase.mp hz).1,?_⟩
        rintro ⟨x,hx,fit⟩
        have x0 : x=0 := (Submodule.mem_bot K).mp hx
        exact vi (by simpa only [x0,Pi.zero_apply] using (fit i i.isLt hi).symm)
      exact (Nat.min_le_left _ _).trans (Finset.card_le_card incl)
    have rb : 2*r ≤ h := by
      have q : r ≤ h/2 := Nat.min_le_right _ _
      omega
    have hm : MaskInvariant c (⊥ : Submodule K (Fin s → K)) := by
      intro z x hx
      rw [(Submodule.mem_bot K).mp hx]
      exact (Submodule.mem_bot K).mpr (by funext i; simp [blockMask])
    have move : ∀ x ∈ (⊥ : Submodule K (Fin s → K)), N x ∈ T.range := by
      intro x hx
      rw [(Submodule.mem_bot K).mp hx,map_zero]
      exact T.range.zero_mem
    have primitive_range (P : K[X]) (deg : P.natDegree+1≤2*r) :
        N (weightedEval c v P) - weightedEval c v (primitive P) ∈ T.range := by
      let u : D := ⟨weightedEval c w (P*I),⟨P*I,rfl⟩⟩
      have z := kill (primitive_paid P (deg.trans rb))
      rw [map_sub,split P,map_add,map_add,read] at z
      have e : N (weightedEval c v P) + T u = weightedEval c v (primitive P) :=
        sub_eq_zero.mp z
      refine ⟨-u,?_⟩
      rw [map_neg,←e,sub_add_eq_sub_sub,sub_self,zero_sub]
    simpa only [finrank_bot,zero_add] using
      ERK8PaidField.outgoing_nodal_gain_paid c v ⊥ T.range N nc hm bot_le move r
        (fun n pos le => (ho.natCast_isUnit pos (le.trans (rb.trans pay))).ne_zero)
        covered primitive_range
  · have kerRank : k ≤ finrank K T.ker := by
      by_cases kz : k=0
      · simp [kz]
      let B := weightedBand c w k
      have bm : k ≤ m := Nat.min_le_left _ _
      have bg : k ≤ h-g := Nat.min_le_right _ _
      have bD : B ≤ D := by
        rintro _ ⟨a,rfl⟩
        exact ⟨ofFn k a,rfl⟩
      let L : B →ₗ[K] D := Submodule.inclusion bD
      have Lzero (x : B) : L x ∈ T.ker := by
        obtain ⟨a,ea⟩ : ∃ a : Fin k → K, weightedEval c w (ofFn k a) = x.val :=
          x.property
        have hd : (ofFn k a).natDegree ≤ k-1 := by
          have lt := ofFn_natDegree_lt (Nat.pos_of_ne_zero kz) a
          omega
        have mulEq : x.val = w * evalNodes A (ofFn k a) := by
          rw [←ea]
          funext i
          simp [weightedEval_apply,c,mul_comm]
        have xF : x.val ∈ zeroSpace A (g+(k-1)) := by
          rw [mulEq]
          exact zeroSpace_mul_treeSpace ho (by omega) wh (evalNodes_mem_treeSpace A _ hd)
        have advance : mat A x.val ∈ zeroSpace A (g+(k-1)+1) :=
          mat_zeroSpace ho _ (by omega) xF
        change diag v (mat A x.val) = 0
        exact kill (zeroSpace_mono A (by omega) advance)
      let J := L.codRestrict T.ker Lzero
      have inj : Function.Injective J := by
        intro x y e
        exact Subtype.ext (congrArg (fun u : T.ker => ((u.val : D).val)) e)
      have lo := LinearMap.finrank_le_finrank_of_injective inj
      rw [show finrank K B = k from weightedBand_rank c w k bm] at lo
      exact lo
    have nullity := T.finrank_range_add_finrank_ker
    rw [dimD] at nullity
    omega

/-- A grade-g head whose entire clock band fits by grade h+1 cannot
exhaust that grade when h≥3. Saturation would make the whole grade
clock-invariant, forcing two incoming directions rather than just one. -/
theorem sites_lt_rank_of_paid_band (ho : HasOrder p A b)
    (strict : ∀ i j, i ≤ j → A i j = 0) (wh : w ∈ zeroSpace A g)
    (depth : 3 ≤ h) (pay : h+2 ≤ p)
    (fits : g + (weightedSites (nodes A) w).card ≤ h+2) :
    (weightedSites (nodes A) w).card < finrank K (zeroSpace A (h+1)) := by
  let c := nodes A
  let m := (weightedSites c w).card
  change g + m ≤ h+2 at fits
  change m < _
  have band (j k : ℕ) (paid : k ≤ p) (budget : k = 0 ∨ g+k ≤ j+1) :
      weightedBand c w k ≤ zeroSpace A j := by
    intro x hx
    obtain ⟨P,hP,rfl⟩ := mem_weightedBand.mp hx
    by_cases z : P = 0
    · rw [z,map_zero]
      exact (zeroSpace A j).zero_mem
    have deg := (natDegree_lt_iff_degree_lt z).mpr hP
    have eq : weightedEval c w P = w * evalNodes A P := by
      funext i
      simp [weightedEval_apply,c,mul_comm]
    rw [eq]
    exact zeroSpace_mono A (by omega : g+P.natDegree ≤ j)
      (zeroSpace_mul_treeSpace ho (n:=P.natDegree) (by omega) wh
        (evalNodes_mem_treeSpace A P le_rfl))
  have prev : m-1 ≤ finrank K (zeroSpace A h) := by
    rw [← weightedBand_rank c w (m-1) (Nat.sub_le m 1)]
    exact Submodule.finrank_mono (band h (m-1) (by omega) (by omega))
  by_contra! small
  have full : (weightedEval c w).range = zeroSpace A (h+1) := by
    rw [← weightedBand_eq_range c w m le_rfl]
    refine Submodule.eq_of_le_of_finrank_le (band (h+1) m (by omega) (Or.inr fits)) ?_
    rw [weightedBand_rank c w m le_rfl]
    exact small
  have mask : MaskInvariant c (zeroSpace A (h+1)) := by
    rw [← full]
    exact clock_mask_invariant (fun _ hx => weighted_range_clock c w hx)
  have causal : StrictlyCausal (mat A) := by
    intro i x y pre
    have z := causal_mat strict i (x-y) (fun k hk => sub_eq_zero.mpr (pre k hk))
    simpa only [map_sub,Pi.sub_apply,sub_eq_zero] using z
  have gain : finrank K (zeroSpace A h) + 2 ≤ finrank K (zeroSpace A (h+1)) := by
    apply ERK8PaidField.incoming_nodal_gain_paid c 1 (zeroSpace A h) (zeroSpace A (h+1))
      (mat A) causal mask (zeroSpace_mono A (Nat.le_succ h))
      (fun _ hx => mat_zeroSpace ho h (by omega) hx) 2
      (fun n pos le => (ho.natCast_isUnit (n:=n) pos (by omega)).ne_zero)
    · exact paid_failed_clock_blocks (j:=h+1) ho pay le_rfl mask (by omega)
    · intro P hp
      have ev (Q : K[X]) : weightedEval c 1 Q = evalNodes A Q := by
        ext i
        simp [c]
      rw [ev,ev]
      exact ERK8PaidField.primitive_defect_paid (q:=h) ho P (by omega) (by omega)
  omega

/-- Exactly three distinct quadratic-dirty abscissae force a fourth
grade-four defect at any strict explicit width, over any order-five field. -/
theorem gradeFour_rank_ge_four_of_three_dirty (ho : HasOrder p A b) (pay : 5 ≤ p)
    (strict : ∀ i j, i ≤ j → A i j = 0)
    (dirty : (weightedSites (nodes A) (monomialStageDefect A 1)).card = 3) :
    4 ≤ finrank K (zeroSpace A 4) := by
  have cost := sites_lt_rank_of_paid_band (h:=3) ho strict (monomialStageDefect_mem A 1)
    (by decide) pay (by rw [dirty])
  rw [dirty] at cost
  exact cost

end
end RKResearch.Certified.Graded.CleanDirty
