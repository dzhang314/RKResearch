module

public import RKCert.ReviewedNative.ERK8PaidNodalGain
public import RKCert.ReviewedNative.GradedProducts
public import RKCert.ReviewedNative.WeightedClockBand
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

end
end RKResearch.Certified.Graded.CleanDirty
