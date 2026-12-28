module
public import RKCert.ReviewedNative.Chronological.ThreeSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace RKResearch.Certified.Graded.Chronological
open Module
open scoped Classical
noncomputable section
variable {K F : Type*} [Field K] [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : ℕ}

/-- Choose an exact common mesh divisible by the squared accuracy
parameter, allowing a literal integer smoothing radius. -/
theorem mesh_exists_radius {q : ℕ} (d : Fin q→ℕ) (hd : ∀ j,0 < d j) (h : ℕ) (hh : 0 < h) :
    ∃ N R : ℕ,0 < R ∧ N=h*h*R ∧ ∃ L : Fin q→ℕ,∀ j,d j*L j=N := by
  obtain ⟨N₀,_,hn,L₀,hL⟩ := mesh_exists d hd 1 (by decide)
  refine ⟨h*h*N₀,N₀,hn,rfl,fun j=>h*h*L₀ j,?_⟩
  intro j
  rw [show d j*(h*h*L₀ j)=h*h*(d j*L₀ j) by ring,hL]

/-- Actual rank displacement on a kept group's block. All quantities
refer to its initial visible population, mark count and active cap. -/
theorem paidWord_group_rank_distance {p : ℕ} {A : Matrix (Fin n) (Fin n) K} {b : Fin n→K}
    (hord : RKResearch.Certified.Graded.HasACWordOrder p A b)
    (g j t a e x h L : ℕ) (hh : 0 < h) (hgj : g≤j) (hjt : j≤t) (hjp : j < p)
    (hax : a≤x) (hxe : x≤e)
    (hwidth : ((activePositions (paidWordDefect A b p g) (acWordSpace A g)).filter
       (fun i=>a≤ i.val ∧ i.val < e)).card≤L)
    (hL : 16*h*h*L≤visiblePop p g)
    (hmarks : 16*h*h*windowMarks (paidWordDefect A b p) (acWordSpace A) g t≤visiblePop p g)
    (hG : 16*h*h*(t-g)≤visiblePop p g) :
    |(prefixActive (activePositions (paidWordDefect A b p j) (acWordSpace A j)) x:F)/
      (visiblePop p j:F)-
      (prefixActive (activePositions (paidWordDefect A b p g) (acWordSpace A g)) a:F)/
      (visiblePop p g:F)|≤1/(4*(h:F)^2) := by
  let D := paidWordDefect A b p
  let V := acWordSpace A
  let m := visiblePop p g
  let m' := visiblePop p j
  let k := prefixActive (activePositions (D g) (V g)) a
  let k' := prefixActive (activePositions (D j) (V j)) x
  let M := windowMarks D V g t
  have hpre := block_prefix_rank_variation D V paidWordDefect_mono (fun _ _ h=>acWordSpace_mono A h) paidWordDefect_le g j t a e x hgj hjt hax hxe
  have hk : k≤m := by
    change prefixActive (activePositions (D g) (V g)) a≤visiblePop p g
    unfold visiblePop
    rw [← paidWord_active_card hord g (by omega)]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have hm : 0 < m := by dsimp [m,visiblePop]; omega
  have hm' : 0 < m' := by dsimp [m',visiblePop]; omega
  have hdist : k'≤k+L+M ∧ k≤k'+L+M := by
    have h1 := hpre.1
    have h2 := hpre.2
    change k'≤k+_+M at h1
    change k≤k'+M at h2
    change ((activePositions (D g) (V g)).filter (fun i=>a≤ i.val ∧ i.val < e)).card≤L at hwidth
    omega
  have hpop := visiblePop_lipschitz p g j hgj
  have hpop' : m≤m'+(t-g) ∧ m'≤m+(t-g) := by
    change m≤m'+(j-g) ∧ m'≤m+(j-g) at hpop
    omega
  have hdistF : |(k':F)-(k:F)|≤((L+M:ℕ):F) := by
    rw [abs_le]
    constructor
    · have he : (k:F)≤(k':F)+((L+M:ℕ):F) := by exact_mod_cast (show k≤k'+(L+M) from by omega)
      linarith
    · have he : (k':F)≤(k:F)+((L+M:ℕ):F) := by exact_mod_cast (show k'≤k+(L+M) from by omega)
      linarith
  have hpopF : |(m':F)-(m:F)|≤((t-g:ℕ):F) := by
    rw [abs_le]
    constructor
    · have he : (m:F)≤(m':F)+((t-g:ℕ):F) := by exact_mod_cast hpop'.1
      linarith
    · have he : (m':F)≤(m:F)+((t-g:ℕ):F) := by exact_mod_cast hpop'.2
      linarith
  have hd := normalized_rank_distance (m:F) (m':F) (k:F) (k':F) ((L+M:ℕ):F) ((t-g:ℕ):F)
    (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hm') (Nat.cast_nonneg _) (by exact_mod_cast hk) hdistF hpopF
  change |(k':F)/(m':F)-(k:F)/(m:F)|≤_
  refine hd.trans ?_
  have hhp : 0 < (h:F) := Nat.cast_pos.mpr hh
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr hm') (mul_pos (by norm_num) (sq_pos_of_pos hhp))).mpr
  have hL' : (16:F)*(h:F)*(h:F)*(L:F)≤(m:F) := by exact_mod_cast hL
  have hM' : (16:F)*(h:F)*(h:F)*(M:F)≤(m:F) := by exact_mod_cast hmarks
  have hG' : (16:F)*(h:F)*(h:F)*((t-g:ℕ):F)≤(m:F) := by exact_mod_cast hG
  have he : (m:F)≤(m':F)+((t-g:ℕ):F) := by exact_mod_cast hpop'.1
  have hh2 : (1:F)≤h := by exact_mod_cast hh
  have hprod : (1:F)≤(h:F)*(h:F) := by
    calc
      1=(1:F)*1 := by norm_num
      _≤(h:F)*(h:F) := mul_le_mul hh2 hh2 (by norm_num) hhp.le
  have hgsmall : (16:F)*((t-g:ℕ):F)≤(m:F) := by
    have he' := mul_le_mul_of_nonneg_right hprod (Nat.cast_nonneg (t-g) : 0≤((t-g:ℕ):F))
    have he'' := mul_le_mul_of_nonneg_left he' (by norm_num : (0:F)≤16)
    nlinarith only [he'',hG']
  push_cast
  nlinarith only [hL',hM',hG',he,hgsmall]

/-- Exact integer mesh distance at most one quarter of the radius
from any point in a retained block to its initial left-endpoint rank. -/
theorem paidWord_group_mesh_close {p : ℕ} {A : Matrix (Fin n) (Fin n) K} {b : Fin n→K}
    (hord : RKResearch.Certified.Graded.HasACWordOrder p A b)
    (g j t a e x h L N R Lg Lj : ℕ) (hh : 0 < h) (hgj : g≤j) (hjt : j≤t) (hjp : j < p)
    (hax : a≤x) (hxe : x≤e)
    (hwidth : ((activePositions (paidWordDefect A b p g) (acWordSpace A g)).filter
       (fun i=>a≤ i.val ∧ i.val < e)).card≤L)
    (hL : 16*h*h*L≤visiblePop p g)
    (hmarks : 16*h*h*windowMarks (paidWordDefect A b p) (acWordSpace A) g t≤visiblePop p g)
    (hG : 16*h*h*(t-g)≤visiblePop p g)
    (hN : N=h*h*R) (hR : 0 < R)
    (hLg : visiblePop p g*Lg=N) (hLj : visiblePop p j*Lj=N) :
    let k := prefixActive (activePositions (paidWordDefect A b p g) (acWordSpace A g)) a*Lg
    let k' := prefixActive (activePositions (paidWordDefect A b p j) (acWordSpace A j)) x*Lj
    k≤k'+R ∧ k'≤k+R := by
  let k := prefixActive (activePositions (paidWordDefect A b p g) (acWordSpace A g)) a
  let k' := prefixActive (activePositions (paidWordDefect A b p j) (acWordSpace A j)) x
  let m := visiblePop p g
  let m' := visiblePop p j
  have hm : 0 < m := by dsimp [m,visiblePop]; omega
  have hm' : 0 < m' := by dsimp [m',visiblePop]; omega
  have hNpos : 0 < N := hN.symm ▸ Nat.mul_pos (Nat.mul_pos hh hh) hR
  have hh' : (0:ℚ)< h := Nat.cast_pos.mpr hh
  have hN' : (0:ℚ)<N := Nat.cast_pos.mpr hNpos
  have hLg' : (m:ℚ)*(Lg:ℚ)=(N:ℚ) := by exact_mod_cast hLg
  have hLj' : (m':ℚ)*(Lj:ℚ)=(N:ℚ) := by exact_mod_cast hLj
  have hN'' : (N:ℚ)=(h:ℚ)*(h:ℚ)*(R:ℚ) := by exact_mod_cast hN
  have hd := paidWord_group_rank_distance (F:=ℚ) hord g j t a e x h L hh hgj hjt hjp hax hxe hwidth hL hmarks hG
  change |(k':ℚ)/(m':ℚ)-(k:ℚ)/(m:ℚ)|≤_ at hd
  have hg : (k:ℚ)/(m:ℚ)=(k:ℚ)*(Lg:ℚ)/(N:ℚ) := by
    rw [← hLg']
    have hm0 : (m:ℚ)≠0 := (Nat.cast_pos.mpr hm).ne'
    have hL0 : (Lg:ℚ)≠0 := by
      intro hz
      rw [hz,mul_zero] at hLg'
      exact hN'.ne' hLg'.symm
    field_simp
  have hj' : (k':ℚ)/(m':ℚ)=(k':ℚ)*(Lj:ℚ)/(N:ℚ) := by
    rw [← hLj']
    have hm0 : (m':ℚ)≠0 := (Nat.cast_pos.mpr hm').ne'
    have hL0 : (Lj:ℚ)≠0 := by
      intro hz
      rw [hz,mul_zero] at hLj'
      exact hN'.ne' hLj'.symm
    field_simp
  rw [hg,hj',← sub_div,abs_le] at hd
  have h1 := (le_div_iff₀ hN').mp hd.1
  have h2 := (div_le_iff₀ hN').mp hd.2
  have hprod : (1:ℚ)/(4*(h:ℚ)^2)*(N:ℚ)=(R:ℚ)/4 := by rw [hN'']; field_simp <;> ring
  rw [neg_mul,hprod] at h1
  rw [hprod] at h2
  have hc1 : (k:ℚ)*(Lg:ℚ)≤(k':ℚ)*(Lj:ℚ)+R := by nlinarith only [h1,(Nat.cast_nonneg R : (0:ℚ)≤(R:ℚ))]
  have hc2 : (k':ℚ)*(Lj:ℚ)≤(k:ℚ)*(Lg:ℚ)+R := by nlinarith only [h2,(Nat.cast_nonneg R : (0:ℚ)≤(R:ℚ))]
  exact ⟨by exact_mod_cast hc1,by exact_mod_cast hc2⟩


/-- Block weight at the initial left-endpoint rank. This replaces the
maximum over a block by a single representative with a narrower
separated-side radius; the larger radius is used in the U sum. -/
def meshWeight {m : ℕ} (r : Fin m→ℕ) (R x : ℕ) (η S : F) : F :=
  η+((min (outerLeftMarks r R x).card (outerRightMarks r R x).card:ℕ):F)/S

theorem meshWeight_lower {m : ℕ} (r : Fin m→ℕ) (R x : ℕ) (η S : F) (hS : 0≤ S) :
    η≤meshWeight r R x η S := le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hS)

theorem meshWeight_upper {m : ℕ} (r : Fin m→ℕ) (R x : ℕ) (η S : F) (hS : 0 < S) :
    meshWeight r R x η S≤η+(m:F)/S := by
  unfold meshWeight
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ hS.le
  exact_mod_cast (min_le_left _ _).trans (by
    unfold outerLeftMarks
    exact (Finset.card_filter_le _ _).trans_eq (by simp))

theorem meshWeight_tent {m : ℕ} (r : Fin m→ℕ) (R x : ℕ) (η S : F) (hS : 0 < S) (i : Fin m)
    (hx : x≤r i+R) (hi : r i≤x+R) :
    meshWeight r R x η S≤η+((min (strictRankBelow r i) (strictRankAbove r i):ℕ):F)/S := by
  unfold meshWeight
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ hS.le
  exact_mod_cast mesh_rank_tent_local r R x i hx hi

theorem meshWeight_wider_le {m : ℕ} (r : Fin m→ℕ) (R x y : ℕ) (η S : F) (hS : 0 < S)
    (hx : x≤y+R) (hy : y≤x+R) :
    meshWeight r (R+R) y η S≤meshWeight r R x η S := by
  unfold meshWeight
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ hS.le
  have hl : (outerLeftMarks r (R+R) y).card≤(outerLeftMarks r R x).card := by
    apply Finset.card_le_card
    intro i hi
    simp only [outerLeftMarks,Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
    omega
  have hr : (outerRightMarks r (R+R) y).card≤(outerRightMarks r R x).card := by
    apply Finset.card_le_card
    intro i hi
    simp only [outerRightMarks,Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
    omega
  exact_mod_cast min_le_min hl hr

/-- The arithmetic width and grade budgets of a kept group imply
the hypotheses of the block-rank comparison. -/
theorem kept_group_rank_budgets (p g h s : ℕ) (hs : s=Nat.sqrt (visiblePop p g))
    (hh : 2≤h) (hbig : 32*scaleGroup h*h*h*h≤s) :
    16*h*h*(h*s)≤visiblePop p g ∧ 16*h*h*scaleGroup h≤visiblePop p g := by
  have hm : s*s≤visiblePop p g := hs.symm ▸ Nat.sqrt_le _
  have hG : 0 < scaleGroup h := scaleGroup_pos h (by omega)
  have h1 : 16*h*h*h≤s := by
    calc
      _≤32*h*h*h := by
        exact Nat.mul_le_mul_right h (Nat.mul_le_mul_right h (Nat.mul_le_mul_right h (by decide)))
      _≤_ := by
        rw [show 32*scaleGroup h*h*h*h=scaleGroup h*(32*h*h*h) by ring] at hbig
        exact (Nat.le_mul_of_pos_left (32*h*h*h) hG).trans hbig
  have h2 : 16*h*h*scaleGroup h≤s := by
    calc
      _≤32*scaleGroup h*h*h*h := by
        have he : 16≤32*h := by omega
        have hh' := Nat.mul_le_mul_right (h*h*scaleGroup h) he
        convert hh' using 1 <;> ring
      _≤s := hbig
  constructor
  · rw [show 16*h*h*(h*s)=(16*h*h*h)*s by ring]
    exact (Nat.mul_le_mul_right s h1).trans hm
  · have hspos : 0 < s := by
      have := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 32) hG) (by omega : 0 < h)) (by omega : 0 < h)) (by omega : 0 < h)
      omega
    exact (h2.trans (Nat.le_mul_of_pos_right s hspos)).trans hm

/-- Weighted birth count on a physical partition equals the sum of
the block weight at every actual mark site. -/
theorem weighted_partition_birth {c : ℕ} (P : PhysicalCuts n c) (S : Finset (Fin n)) (H : Fin c→F) :
    (∑ k : Fin c,H k*((S.filter (fun i=>P.cut k.val≤ i.val ∧ i.val < P.cut (k.val+1))).card:F))=
      ∑ i∈S,H (P.cell i) := by
  simp only [← P.cell_interval_iff,Finset.card_filter,Nat.cast_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [apply_ite Nat.cast, Nat.cast_one,Nat.cast_zero,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_eq_single (P.cell i)]
  · simp
  · intro j _ hji
    rw [if_neg (Ne.symm hji)]
  · simp

/-- The weighted physical group mark sum enumerates the actual mark
atoms, with each atom retaining its site and grade. -/
theorem ScheduledGroup.weightedMarks_atoms {D V : ℕ→Submodule K (Fin n→K)} {g h s : ℕ}
    (Q : ScheduledGroup F D V g h s) (H : Fin Q.blocks→F)
    (hD : Monotone D) (hV : Monotone V) :
    Q.weightedMarks H=∑ i : MarkAtom D V g (scaleGroup h),H (Q.cuts.cell (markAtomSite i)) := by
  unfold ScheduledGroup.weightedMarks
  have he (k : Fin Q.blocks) :
      sectionMarkCount D V (Q.cuts.cut k.val) (Q.cuts.cut (k.val+1)) g (g+scaleGroup h)=
      ∑ u∈Finset.range (scaleGroup h),
        (((birthPositions D (g+u)).filter (fun i=>Q.cuts.cut k.val≤ i.val ∧ i.val < Q.cuts.cut (k.val+1))).card+
        ((birthPositions V (g+u)).filter (fun i=>Q.cuts.cut k.val≤ i.val ∧ i.val < Q.cuts.cut (k.val+1))).card) :=
    (sectionMarkCount_birth D V hD hV _ _ g (scaleGroup h) (Q.cuts.mono (Nat.le_succ _))).symm
  simp only [he,Nat.cast_sum,Nat.cast_add,mul_add,Finset.mul_sum,Finset.sum_add_distrib]
  rw [Finset.sum_comm,Finset.sum_comm (s:=Finset.univ)]
  simp only [weighted_partition_birth]
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_sum_type,markAtomSite,Finset.sum_coe_sort]
  rw [Finset.sum_add_distrib]
  rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;> exact Finset.sum_coe_sort _ _ |>.symm

end
end RKResearch.Certified.Graded.Chronological
