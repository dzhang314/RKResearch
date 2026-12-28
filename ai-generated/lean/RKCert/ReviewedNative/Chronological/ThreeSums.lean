module
public import RKCert.ReviewedNative.Chronological.GroupSchedule
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
namespace RKResearch.Certified.Graded.Chronological
open Module Matrix
open scoped Classical
noncomputable section
variable {K F : Type*} [Field K] [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {n : ℕ}

def ScheduledBlock.ratioSum {D V : ℕ→Submodule K (Fin n→K)} {a e g G T q M : ℕ}
    (B : ScheduledBlock F D V a e g G T q M) (u j : ℕ) : F :=
  ∑ i∈runStarts B.cells (fun k=>B.fee u k≤1),
    (runNumerator D V (a+B.cuts.cut i) (a+B.cuts.cut (runEnd B.cells (fun k=>B.fee u k≤1) i)) g j (g+G):F)/
    (runDenominator D V (a+B.cuts.cut i) (a+B.cuts.cut (runEnd B.cells (fun k=>B.fee u k≤1) i)) g j (g+G):F)

def ScheduledGroup.Praw {D V : ℕ→Submodule K (Fin n→K)} {g h s : ℕ}
    (Q : ScheduledGroup F D V g h s) (H : Fin Q.blocks→F) : F :=
  ∑ u∈Finset.range (scaleWindows h),∑ j∈Finset.range (scaleGroup h),∑ k : Fin Q.blocks,
    H k*(Q.block k).ratioSum u (g+j)

def ScheduledGroup.weightedMarks {D V : ℕ→Submodule K (Fin n→K)} {g h s : ℕ}
    (Q : ScheduledGroup F D V g h s) (H : Fin Q.blocks→F) : F :=
  ∑ k,H k*(sectionMarkCount D V (Q.cuts.cut k.val) (Q.cuts.cut (k.val+1)) g (g+scaleGroup h):F)

/-- The local P estimate with the actual cell fees averaged over
windows, with no loss from the number of grades in a group. -/
theorem ScheduledGroup.Praw_paid {D V : ℕ→Submodule K (Fin n→K)} {g h s : ℕ}
    (Q : ScheduledGroup F D V g h s) (H : Fin Q.blocks→F)
    (hH : ∀ k,0≤ H k) :
    ((scaleT h-27:ℕ):F)*Q.Praw H≤
      2*((scaleT h-27:ℕ):F)*(scaleWindows h:F)*(scaleGroup h:F)*(∑ k,H k)+
      (scaleGroup h:F)*Q.weightedMarks H := by
  let T := scaleT h
  let q := scaleWindows h
  let G := scaleGroup h
  let W := (T-27:ℕ)
  let f (k : Fin Q.blocks) (u : ℕ) : F := ∑ l∈Finset.range (Q.block k).cells,((Q.block k).fee u l:F)
  have hh (u j : ℕ) (hu : u < q) (hj : j < G) :
      (∑ k,H k*(Q.block k).ratioSum u (g+j))≤2*(∑ k,H k)+∑ k,H k*f k u := by
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun k _=>
      mul_le_mul_of_nonneg_left ((Q.block k).blockFee u hu (g+j) (by omega) (by omega)) (hH k))
    change (∑ k,H k*(Q.block k).ratioSum u (g+j))≤∑ k,H k*(2+f k u) at h
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul] at h
    simpa [mul_comm] using h
  have hj (u : ℕ) (hu : u < q) :
      (∑ j∈Finset.range G,∑ k,H k*(Q.block k).ratioSum u (g+j))≤
        2*(G:F)*(∑ k,H k)+(G:F)*(∑ k,H k*f k u) := by
    have h := Finset.sum_le_sum (s:=Finset.range G) (fun j hj=>hh u j hu (Finset.mem_range.mp hj))
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Finset.sum_add_distrib] at h
    calc
      _≤_ := h
      _=_ := by ring
  have hu := Finset.sum_le_sum (s:=Finset.range q) (fun u hu=>hj u (Finset.mem_range.mp hu))
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.mul_sum] at hu
  change Q.Praw H≤(q:F)*(2*(G:F)*(∑ k,H k))+(G:F)*(∑ u∈Finset.range q,∑ k,H k*f k u) at hu
  rw [Finset.sum_comm] at hu
  simp only [← Finset.mul_sum] at hu
  have hp (k : Fin Q.blocks) : (W:F)*(∑ u∈Finset.range q,f k u)≤
       (sectionMarkCount D V (Q.cuts.cut k.val) (Q.cuts.cut (k.val+1)) g (g+G):F) := by
    dsimp only [f,W]
    simp only [← Nat.cast_sum]
    exact_mod_cast (Q.block k).paid
  have hf := Finset.sum_le_sum (s:=Finset.univ) (fun k _=>mul_le_mul_of_nonneg_left (hp k) (hH k))
  change (∑ k,H k*((W:F)*(∑ u∈Finset.range q,f k u)))≤Q.weightedMarks H at hf
  have hf' : (W:F)*(∑ k,H k*(∑ u∈Finset.range q,f k u))≤Q.weightedMarks H := by
    rw [Finset.mul_sum]
    simpa only [mul_left_comm] using hf
  have hb := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg W : 0≤(W:F))
  change (W:F)*Q.Praw H≤2*(W:F)*(q:F)*(G:F)*(∑ k,H k)+(G:F)*Q.weightedMarks H
  calc
    _≤_ := hb
    _=2*(W:F)*(q:F)*(G:F)*(∑ k,H k)+(G:F)*((W:F)*(∑ k,H k*(∑ u∈Finset.range q,f k u))) := by ring
    _≤_ := add_le_add_right (mul_le_mul_of_nonneg_left hf' (Nat.cast_nonneg G)) _

/-- Normalized P estimate with the fixed scale constants. -/
theorem ScheduledGroup.P_average_le {D V : ℕ→Submodule K (Fin n→K)} {g h s : ℕ}
    (Q : ScheduledGroup F D V g h s) (H : Fin Q.blocks→F)
    (hH : ∀ k,0≤ H k) (hH3 : ∀ k,H k≤3) (hh : 2≤h) :
    Q.Praw H/(scaleWindows h:F)≤
      18*(scaleGroup h:F)*(s:F)/(h:F)+(1+4/(h:F))*Q.weightedMarks H := by
  let T := scaleT h
  let W := T-27
  let q := scaleWindows h
  let G := scaleGroup h
  have hq : 0 < (q:F) := Nat.cast_pos.mpr (scaleWindows_pos h)
  have hw : 0 < (W:F) := Nat.cast_pos.mpr (by have h' := scaleT_pos h (by omega); dsimp [W,T]; omega)
  have hhp : 0 < (h:F) := Nat.cast_pos.mpr (by omega)
  have hB : (∑ k,H k)≤3*(Q.blocks:F) := by
    have hh' := Finset.sum_le_sum (s:=Finset.univ) (fun k _=>hH3 k)
    simpa [mul_comm] using hh'
  have hbc : (h:F)*(Q.blocks:F)≤3*(s:F) := by exact_mod_cast Q.blocks_bound
  have hA : 2*(G:F)*(∑ k,H k)≤18*(G:F)*(s:F)/(h:F) := by
    apply (le_div_iff₀ hhp).mpr
    have he := mul_le_mul_of_nonneg_left hB hhp.le
    have hsum : (h:F)*(∑ k,H k)≤9*(s:F) := by
      calc
        _≤(h:F)*(3*(Q.blocks:F)) := he
        _=3*((h:F)*(Q.blocks:F)) := by ring
        _≤3*(3*(s:F)) := mul_le_mul_of_nonneg_left hbc (by norm_num)
        _=_ := by ring
    calc
      _=2*(G:F)*((h:F)*(∑ k,H k)) := by ring
      _≤2*(G:F)*(9*(s:F)) := mul_le_mul_of_nonneg_left hsum (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      _=_ := by ring
  have hW : 0≤Q.weightedMarks H := Finset.sum_nonneg (fun k _=>mul_nonneg (hH k) (Nat.cast_nonneg _))
  have hf := Q.Praw_paid H hH
  change (W:F)*Q.Praw H≤2*(W:F)*(q:F)*(G:F)*(∑ k,H k)+(G:F)*Q.weightedMarks H at hf
  have hr : Q.Praw H/(q:F)≤2*(G:F)*(∑ k,H k)+(G:F)*Q.weightedMarks H/((q:F)*(W:F)) := by
    apply (div_le_iff₀ hq).mpr
    apply (le_of_mul_le_mul_left ?_ hw)
    convert hf using 1 <;> field_simp <;> ring
  have hs := scale_fee_ratio h hh
  have hs' : (h:F)*(G:F)≤((h:F)+4)*((q:F)*(W:F)) := by exact_mod_cast hs
  have hratio : (G:F)/((q:F)*(W:F))≤1+4/(h:F) := by
    apply (div_le_iff₀ (mul_pos hq hw)).mpr
    apply (le_of_mul_le_mul_right ?_ hhp)
    convert hs' using 1 <;> field_simp <;> ring
  refine hr.trans (add_le_add hA ?_)
  rw [mul_div_assoc,show (G:F)*(Q.weightedMarks H/((q:F)*(W:F)))=
    ((G:F)/((q:F)*(W:F)))*Q.weightedMarks H by ring]
  exact mul_le_mul_of_nonneg_right hratio hW


/-- Arbitrary weight sums on consecutive physical subintervals;
this is the weighted analogue of cut_active_count_sum. -/
theorem cut_interval_weight_sum {M : Type*} [AddCommMonoid M] {w c : ℕ}
    (P : PhysicalCuts w c) (a r s : ℕ) (hrs : r≤s) (S : Finset (Fin n)) (f : Fin n→M) :
    (∑ k∈Finset.Ico r s,∑ i∈S.filter (fun i=>a+P.cut k≤ i.val ∧ i.val < a+P.cut (k+1)), f i)=
      ∑ i∈S.filter (fun i=>a+P.cut r≤ i.val ∧ i.val < a+P.cut s), f i := by
  have hstep (q : ℕ) :
      (∑ k∈Finset.range q,∑ i∈S.filter (fun i=>a+P.cut (r+k)≤ i.val ∧ i.val < a+P.cut (r+k+1)), f i)=
      ∑ i∈S.filter (fun i=>a+P.cut r≤ i.val ∧ i.val < a+P.cut (r+q)), f i := by
    induction q with
    | zero =>
      simp only [Finset.range_zero,Finset.sum_empty,add_zero]
      rw [show S.filter (fun i=>a+P.cut r≤ i.val ∧ i.val < a+P.cut r)=∅ from by
        ext i; simp]
      simp
    | succ q ih =>
      rw [Finset.sum_range_succ,ih]
      have h₁ : a+P.cut r≤a+P.cut (r+q) := Nat.add_le_add_left (P.mono (by omega)) a
      have h₂ : a+P.cut (r+q)≤a+P.cut (r+q+1) := Nat.add_le_add_left (P.mono (by omega)) a
      let U := S.filter (fun i=>a+P.cut r≤ i.val ∧ i.val < a+P.cut (r+q))
      let V := S.filter (fun i=>a+P.cut (r+q)≤ i.val ∧ i.val < a+P.cut (r+q+1))
      have hd : Disjoint U V := by
        rw [Finset.disjoint_left]
        intro i hi hj
        simp only [U,V,Finset.mem_filter] at hi hj
        omega
      have he : U∪V=S.filter (fun i=>a+P.cut r≤ i.val ∧ i.val < a+P.cut (r+(q+1))) := by
        ext i
        simp only [U,V,Finset.mem_union,Finset.mem_filter,Nat.add_assoc]
        constructor
        · rintro (⟨hi,ha,hb⟩|⟨hi,ha,hb⟩)
          · exact ⟨hi,ha,lt_of_lt_of_le hb h₂⟩
          · exact ⟨hi,h₁.trans ha,hb⟩
        · rintro ⟨hi,ha,hb⟩
          by_cases hh : i.val < a+P.cut (r+q)
          · exact Or.inl ⟨hi,ha,hh⟩
          · exact Or.inr ⟨hi,le_of_not_gt hh,hb⟩
      change (∑ i∈U,f i)+(∑ i∈V,f i)=_
      rw [← Finset.sum_union hd,he]
  rw [Finset.sum_Ico_eq_sum_range,hstep,show r+(s-r)=s by omega]

theorem good_run_weight_sum_le {M : Type*} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]
    {w c : ℕ} (P : PhysicalCuts w c) (a : ℕ) (good : ℕ→Prop) (S : Finset (Fin n)) (f : Fin n→M)
    (hf : ∀ i,0≤f i) :
    (∑ r∈runStarts c good,∑ i∈S.filter (fun i=>a+P.cut r≤ i.val ∧ i.val < a+P.cut (runEnd c good r)),f i)≤
      ∑ i∈S.filter (fun i=>a≤ i.val ∧ i.val < a+w),f i := by
  have hh (r : ℕ) : (∑ i∈S.filter (fun i=>a+P.cut r≤ i.val ∧ i.val < a+P.cut (runEnd c good r)),f i)=
      ∑ k∈runCells c good r,∑ i∈S.filter (fun i=>a+P.cut k≤ i.val ∧ i.val < a+P.cut (k+1)),f i :=
    (cut_interval_weight_sum P a r (runEnd c good r) (runEnd_spec c good r).1 S f).symm
  simp only [hh]
  rw [sum_runCells]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun k _ _=>Finset.sum_nonneg (fun i _=>hf i))).trans_eq ?_
  have he : Finset.Ico 0 c=Finset.range c := by ext i; simp
  rw [← he,cut_interval_weight_sum P a 0 c (Nat.zero_le _) S f,P.first,P.last,add_zero]

theorem good_run_marks_sum_le {w c : ℕ} (P : PhysicalCuts w c) (a : ℕ) (good : ℕ→Prop)
    (D V : ℕ→Submodule K (Fin n→K)) (hD : Monotone D) (hV : Monotone V) (g t : ℕ) (hgt : g≤t) :
    (∑ r∈runStarts c good,sectionMarkCount D V (a+P.cut r) (a+P.cut (runEnd c good r)) g t)≤
      sectionMarkCount D V a (a+w) g t := by
  have hh (r : ℕ) : sectionMarkCount D V (a+P.cut r) (a+P.cut (runEnd c good r)) g t=
      ∑ k∈runCells c good r,sectionMarkCount D V (a+P.cut k) (a+P.cut (k+1)) g t :=
    (cut_sectionMarks_sum P a r (runEnd c good r) (runEnd_spec c good r).1 D V hD hV g t hgt).symm
  simp only [hh]
  rw [sum_runCells]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=>Nat.zero_le _)).trans_eq ?_
  have he : Finset.Ico 0 c=Finset.range c := by ext i; simp
  rw [← he,cut_sectionMarks_sum P a 0 c (Nat.zero_le _) D V hD hV g t hgt,P.first,P.last,add_zero]

/-- For a block the weighted endpoint term is at most the sum over
its active positions plus the width times its step marks. -/
theorem block_endpoint_sum_le {p : ℕ} {A : Matrix (Fin n) (Fin n) K} {b : Fin n→K}
    (h : RKResearch.Certified.Graded.HasACWordOrder p A b)
    {w c : ℕ} (P : PhysicalCuts w c) (a g j t L : ℕ) (hj : j+1<p)
    (good : ℕ→Prop)
    (hL : ((activePositions (paidWordDefect A b p g) (acWordSpace A g)).filter
      (fun i=>a≤ i.val ∧ i.val < a+w)).card≤L) :
    let D := paidWordDefect A b p
    let V := acWordSpace A
    (∑ r∈runStarts c good,runNumerator D V (a+P.cut r) (a+P.cut (runEnd c good r)) g j t*
      markImbalance D V j (a+P.cut (runEnd c good r)))≤
      (∑ i∈(activePositions (D j) (V j)).filter (fun i=>a≤ i.val ∧ i.val < a+w),
        markImbalance D V j (i.val+1))+L*sectionMarkCount D V a (a+w) j (j+1) := by
  let D := paidWordDefect A b p
  let V := acWordSpace A
  let S := activePositions (D j) (V j)
  have he (r : ℕ) (hr : r∈runStarts c good) :
      runNumerator D V (a+P.cut r) (a+P.cut (runEnd c good r)) g j t≤L := by
    have hrc := (mem_runStarts c good r).mp hr
    have h0 : P.cut 0≤P.cut r := P.mono (Nat.zero_le _)
    have h1 : P.cut (runEnd c good r)≤P.cut c := P.mono (runEnd_le c good r hrc.1.le)
    rw [P.first] at h0
    rw [P.last] at h1
    have hs : (activePositions (D g) (V g)).filter
      (fun i=>a+P.cut r≤ i.val ∧ i.val < a+P.cut (runEnd c good r))⊆
      (activePositions (D g) (V g)).filter (fun i=>a≤ i.val ∧ i.val < a+w) := by
      intro i hi
      simp only [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1,by omega,by omega⟩
    unfold runNumerator
    exact (Nat.sub_le _ _).trans ((min_le_right _ _).trans ((Finset.card_le_card hs).trans hL))
  have hh (r : ℕ) (hr : r∈runStarts c good) := run_endpoint_weighted_bound h
    (a+P.cut r) (a+P.cut (runEnd c good r)) g j t L hj (he r hr)
  have hm (r : ℕ) (hr : r∈runStarts c good) :
      sectionMarkCount D V (a+P.cut r) (a+P.cut (runEnd c good r)) j (j+1)=
      ((birthPositions D j).filter (fun i=>a+P.cut r≤ i.val ∧ i.val < a+P.cut (runEnd c good r))).card+
      ((birthPositions V j).filter (fun i=>a+P.cut r≤ i.val ∧ i.val < a+P.cut (runEnd c good r))).card := by
    rw [← sectionMarkCount_birth D V paidWordDefect_mono (fun _ _ h=>acWordSpace_mono A h)
      _ _ j 1 (Nat.add_le_add_left (P.mono (runEnd_spec c good r).1) a)]
    simp
  have hsum (r : ℕ) (hr : r∈runStarts c good) :
      runNumerator D V (a+P.cut r) (a+P.cut (runEnd c good r)) g j t*
        markImbalance D V j (a+P.cut (runEnd c good r))≤
        (∑ i∈S.filter (fun i=>a+P.cut r≤ i.val ∧ i.val < a+P.cut (runEnd c good r)),
            markImbalance D V j (i.val+1))+L*sectionMarkCount D V (a+P.cut r) (a+P.cut (runEnd c good r)) j (j+1) := by
    rw [hm r hr]
    exact hh r hr
  dsimp only
  refine (Finset.sum_le_sum hsum).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  exact Nat.add_le_add (good_run_weight_sum_le P a good S (fun i=>markImbalance D V j (i.val+1)) (fun _=>Nat.zero_le _))
    (Nat.mul_le_mul_left L (good_run_marks_sum_le P a good D V paidWordDefect_mono (fun _ _ h=>acWordSpace_mono A h) j (j+1) (by omega)))


/-- Integer U numerator on a single block before division by its
root scale squared and its block weight. -/
theorem block_U_numerator_le {p : ℕ} {A : Matrix (Fin n) (Fin n) K} {b : Fin n→K}
    (h : RKResearch.Certified.Graded.HasACWordOrder p A b)
    {w c : ℕ} (P : PhysicalCuts w c) (a g j t L : ℕ) (hj : j+1<p) (hgt : g≤t)
    (good : ℕ→Prop)
    (hL : ((activePositions (paidWordDefect A b p g) (acWordSpace A g)).filter
      (fun i=>a≤ i.val ∧ i.val < a+w)).card≤L) :
    let D := paidWordDefect A b p
    let V := acWordSpace A
    (∑ r∈runStarts c good,runNumerator D V (a+P.cut r) (a+P.cut (runEnd c good r)) g j t*
      runDenominator D V (a+P.cut r) (a+P.cut (runEnd c good r)) g j t)≤
      ((activePositions (D g) (V g)).filter (fun i=>a≤ i.val ∧ i.val < a+w)).card+
        2*L*sectionMarkCount D V a (a+w) g t+L*sectionMarkCount D V a (a+w) j (j+1)+
        (∑ i∈(activePositions (D j) (V j)).filter (fun i=>a≤ i.val ∧ i.val < a+w),
          markImbalance D V j (i.val+1)) := by
  let D := paidWordDefect A b p
  let V := acWordSpace A
  let y (r : ℕ) := runNumerator D V (a+P.cut r) (a+P.cut (runEnd c good r)) g j t
  let mr (r : ℕ) := sectionMarkCount D V (a+P.cut r) (a+P.cut (runEnd c good r)) g t
  let hr (r : ℕ) := markImbalance D V j (a+P.cut (runEnd c good r))
  have hy : (∑ r∈runStarts c good,y r)≤
      ((activePositions (D g) (V g)).filter (fun i=>a≤ i.val ∧ i.val < a+w)).card :=
    (block_numerator_upper P a g j t D V good).trans (min_le_left _ _)
  have hpoint (r : ℕ) (hmem : r∈runStarts c good) : y r≤L := by
    exact ((Finset.single_le_sum (f:=y) (fun _ _=>Nat.zero_le _) hmem).trans hy).trans hL
  have hm := good_run_marks_sum_le P a good D V paidWordDefect_mono (fun _ _ h=>acWordSpace_mono A h) g t hgt
  have hsum := Finset.sum_le_sum (s:=runStarts c good) (fun r hmem=>Nat.mul_le_mul_right (mr r) (hpoint r hmem))
  rw [← Finset.mul_sum] at hsum
  have hsum' : (∑ r∈runStarts c good,y r*mr r)≤L*sectionMarkCount D V a (a+w) g t :=
    hsum.trans (Nat.mul_le_mul_left L hm)
  have hh := block_endpoint_sum_le h P a g j t L hj good hL
  change (∑ r∈runStarts c good,y r*hr r)≤_ at hh
  change (∑ r∈runStarts c good,y r*(1+hr r+2*mr r))≤_
  have he : ∀ r,y r*(1+hr r+2*mr r)=y r+y r*hr r+2*(y r*mr r) := by intro r; ring
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum]
  change (∑ r∈runStarts c good,y r)+(∑ r∈runStarts c good,y r*hr r)+2*(∑ r∈runStarts c good,y r*mr r)≤
    ((activePositions (D g) (V g)).filter (fun i=>a≤ i.val ∧ i.val < a+w)).card+
    2*L*sectionMarkCount D V a (a+w) g t+L*sectionMarkCount D V a (a+w) j (j+1)+
    ∑ i∈(activePositions (D j) (V j)).filter (fun i=>a≤ i.val ∧ i.val < a+w),markImbalance D V j (i.val+1)
  change (∑ r∈runStarts c good,y r*hr r)≤
    (∑ i∈(activePositions (D j) (V j)).filter (fun i=>a≤ i.val ∧ i.val < a+w),markImbalance D V j (i.val+1))+
    L*sectionMarkCount D V a (a+w) j (j+1) at hh
  rw [Nat.mul_assoc 2 L]
  omega

def ScheduledBlock.Uraw {D V : ℕ→Submodule K (Fin n→K)} {a e g G T q M : ℕ}
    (B : ScheduledBlock F D V a e g G T q M) (u j s : ℕ) (H : F) : F :=
  ∑ i∈runStarts B.cells (fun k=>B.fee u k≤1),
    (runNumerator D V (a+B.cuts.cut i) (a+B.cuts.cut (runEnd B.cells (fun k=>B.fee u k≤1) i)) g j (g+G):F)*
    (runDenominator D V (a+B.cuts.cut i) (a+B.cuts.cut (runEnd B.cells (fun k=>B.fee u k≤1) i)) g j (g+G):F)/
      ((s:F)^2*H)

/-- U bound for one block and one grade. The rank-dependent sum can
use a separate, smaller denominator at each actual active site. -/
theorem ScheduledBlock.Uraw_le {p : ℕ} {A : Matrix (Fin n) (Fin n) K} {b : Fin n→K}
    (hord : RKResearch.Certified.Graded.HasACWordOrder p A b)
    {a e g G T q M : ℕ}
    (B : ScheduledBlock F (paidWordDefect A b p) (acWordSpace A) a e g G T q M)
    (hae : a≤e) (u j s L h : ℕ) (hj : j+1<p) (hs : 0 < s) (hh : 0 < h)
    (H : F) (Hrank : Fin n→F) (hH : 1/(h:F)≤H) (hHrank : ∀ i,0 < Hrank i)
    (hcompare : ∀ i,a≤ i.val→i.val < e→Hrank i≤H)
    (hL : ((activePositions (paidWordDefect A b p g) (acWordSpace A g)).filter
      (fun i=>a≤ i.val ∧ i.val < e)).card≤L) :
    let D := paidWordDefect A b p
    let V := acWordSpace A
    B.Uraw u j s H≤(h:F)*(((activePositions (D g) (V g)).filter
      (fun i=>a≤ i.val ∧ i.val < e)).card+2*L*sectionMarkCount D V a e g (g+G)+
      L*sectionMarkCount D V a e j (j+1):ℕ)/(s:F)^2+
      ∑ i∈(activePositions (D j) (V j)).filter (fun i=>a≤ i.val ∧ i.val < e),
        (markImbalance D V j (i.val+1):F)/((s:F)^2*Hrank i) := by
  let D := paidWordDefect A b p
  let V := acWordSpace A
  let N₀ := ((activePositions (D g) (V g)).filter (fun i=>a≤ i.val ∧ i.val < e)).card
  let M₀ := sectionMarkCount D V a e g (g+G)
  let M₁ := sectionMarkCount D V a e j (j+1)
  let S := (activePositions (D j) (V j)).filter (fun i=>a≤ i.val ∧ i.val < e)
  let f := fun i : Fin n=>markImbalance D V j (i.val+1)
  let y := fun r=>runNumerator D V (a+B.cuts.cut r) (a+B.cuts.cut (runEnd B.cells (fun k=>B.fee u k≤1) r)) g j (g+G)
  let κ := fun r=>runDenominator D V (a+B.cuts.cut r) (a+B.cuts.cut (runEnd B.cells (fun k=>B.fee u k≤1) r)) g j (g+G)
  let R := runStarts B.cells (fun k=>B.fee u k≤1)
  have hnum := block_U_numerator_le hord B.cuts a g j (g+G) L hj (by omega) (fun k=>B.fee u k≤1) (by rwa [show a+(e-a)=e by omega])
  rw [show a+(e-a)=e by omega] at hnum
  change (∑ r∈R,y r*κ r)≤N₀+2*L*M₀+L*M₁+∑ i∈S,f i at hnum
  have hnum' : (∑ r∈R,(y r:F)*(κ r:F))≤(N₀+2*L*M₀+L*M₁:ℕ)+(∑ i∈S,(f i:F)) := by
    exact_mod_cast hnum
  have hhp : 0 < (h:F) := Nat.cast_pos.mpr hh
  have hsp : 0 < (s:F)^2 := sq_pos_of_pos (Nat.cast_pos.mpr hs)
  have hHp : 0 < H := (one_div_pos.mpr hhp).trans_le hH
  have hd : 0<(s:F)^2*H := mul_pos hsp hHp
  change (∑ r∈R,(y r:F)*(κ r:F)/((s:F)^2*H))≤
    (h:F)*(N₀+2*L*M₀+L*M₁:ℕ)/(s:F)^2+∑ i∈S,(f i:F)/((s:F)^2*Hrank i)
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  rw [← div_eq_mul_inv]
  have he := div_le_div_of_nonneg_right hnum' hd.le
  rw [add_div] at he
  refine he.trans (add_le_add ?_ ?_)
  · have h' : ((N₀+2*L*M₀+L*M₁:ℕ):F)/((s:F)^2*H)≤
       ((N₀+2*L*M₀+L*M₁:ℕ):F)/((s:F)^2*(1/(h:F))) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hsp (one_div_pos.mpr hhp))
        (mul_le_mul_of_nonneg_left hH hsp.le)
    convert h' using 1
    field_simp
    <;> ring
  · rw [div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    rw [← div_eq_mul_inv,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hsp (hHrank i))
      (mul_le_mul_of_nonneg_left (hcompare i hi'.1 hi'.2) hsp.le)


def ScheduledGroup.Uraw {D V : ℕ→Submodule K (Fin n→K)} {g h s : ℕ}
    (Q : ScheduledGroup F D V g h s) (H : Fin Q.blocks→F) : F :=
  ∑ u∈Finset.range (scaleWindows h),∑ j∈Finset.range (scaleGroup h),∑ k : Fin Q.blocks,
    (Q.block k).Uraw u (g+j) s (H k)

theorem paidWord_group_U_average {p : ℕ} {A : Matrix (Fin n) (Fin n) K} {b : Fin n→K}
    (hord : RKResearch.Certified.Graded.HasACWordOrder p A b) (g h s : ℕ)
    (Q : ScheduledGroup F (paidWordDefect A b p) (acWordSpace A) g h s)
    (hh : 0 < h) (hs : 0 < s) (hp : g+scaleGroup h<p)
    (hm : (activePositions (paidWordDefect A b p g) (acWordSpace A g)).card≤2*s^2)
    (hscale : h*h*h*(2*scaleGroup h+1)≤s)
    (H : Fin Q.blocks→F) (Hrank : ℕ→Fin n→F)
    (hH : ∀ k,1/(h:F)≤H k) (hHrank : ∀ j i,0<Hrank j i)
    (hcompare : ∀ k j i,g≤j→j < g+scaleGroup h→Q.cuts.cut k.val≤ i.val→i.val < Q.cuts.cut (k.val+1)→Hrank j i≤H k) :
    let D := paidWordDefect A b p
    let V := acWordSpace A
    Q.Uraw H/(scaleWindows h:F)≤
      2*(h:F)*(scaleGroup h:F)+(windowMarks D V g (g+scaleGroup h):F)/(h:F)+
      ∑ j∈Finset.range (scaleGroup h),∑ i∈activePositions (D (g+j)) (V (g+j)),
        (markImbalance D V (g+j) (i.val+1):F)/((s:F)^2*Hrank (g+j) i) := by
  let D := paidWordDefect A b p
  let V := acWordSpace A
  let G := scaleGroup h
  let q := scaleWindows h
  let L := h*s
  let m := windowMarks D V g (g+G)
  let a := (activePositions (D g) (V g)).card
  let f := fun j i=>(markImbalance D V j (i.val+1):F)/((s:F)^2*Hrank j i)
  have hD : Monotone D := paidWordDefect_mono
  have hV : Monotone V := fun _ _ h=>acWordSpace_mono A h
  have hq : 0 < (q:F) := Nat.cast_pos.mpr (scaleWindows_pos h)
  have hhp : 0 < (h:F) := Nat.cast_pos.mpr hh
  have hsp : 0 < (s:F) := Nat.cast_pos.mpr hs
  have hstep (j : ℕ) (hj : j < G) :
      (∑ k : Fin Q.blocks,sectionMarkCount D V (Q.cuts.cut k.val) (Q.cuts.cut (k.val+1)) (g+j) (g+j+1))=
        windowMarks D V (g+j) (g+j+1) :=
    cellPartition_sectionMarkCount_sum Q.cuts.partition D V hD hV (g+j) (g+j+1) (by omega)
  have hweight (j : ℕ) :
      (∑ k : Fin Q.blocks,∑ i∈(activePositions (D j) (V j)).filter
        (fun i=>Q.cuts.cut k.val≤ i.val ∧ i.val < Q.cuts.cut (k.val+1)),f j i)=
          ∑ i∈activePositions (D j) (V j),f j i := by
    rw [Fin.sum_univ_eq_sum_range (fun k=>∑ i∈(activePositions (D j) (V j)).filter
      (fun i=>Q.cuts.cut k≤ i.val ∧ i.val < Q.cuts.cut (k+1)),f j i)]
    have ht := cut_interval_weight_sum Q.cuts 0 0 Q.blocks (Nat.zero_le _) (activePositions (D j) (V j)) (f j)
    simp only [zero_add] at ht
    rw [← Nat.Ico_zero_eq_range,ht,Q.cuts.first,Q.cuts.last]
    rw [Finset.filter_true_of_mem (fun i _=>⟨Nat.zero_le _,i.isLt⟩)]
  have hblock (u j : ℕ) (hu : u < q) (hj : j < G) :
      (∑ k : Fin Q.blocks,(Q.block k).Uraw u (g+j) s (H k))≤
        (h:F)*((a:F)+2*(L:F)*(m:F)+(L:F)*(windowMarks D V (g+j) (g+j+1):F))/(s:F)^2+
        ∑ i∈activePositions (D (g+j)) (V (g+j)),f (g+j) i := by
    have hh' := Finset.sum_le_sum (s:=Finset.univ) (fun k _=>
      (Q.block k).Uraw_le hord (Q.cuts.mono (Nat.le_succ _)) u (g+j) s L h (by omega) hs hh
        (H k) (Hrank (g+j)) (hH k) (hHrank (g+j))
        (fun i hi hi'=>hcompare k (g+j) i (by omega) (by omega) hi hi') (Q.active_bound k))
    change (∑ k : Fin Q.blocks,(Q.block k).Uraw u (g+j) s (H k))≤(∑ k : Fin Q.blocks, (
      (h:F)*((((activePositions (D g) (V g)).filter (fun i=>Q.cuts.cut k.val≤ i.val ∧ i.val < Q.cuts.cut (k.val+1))).card+
      2*L*(sectionMarkCount D V (Q.cuts.cut k.val) (Q.cuts.cut (k.val+1)) g (g+G))+
      L*(sectionMarkCount D V (Q.cuts.cut k.val) (Q.cuts.cut (k.val+1)) (g+j) (g+j+1)):ℕ):F)/(s:F)^2+
      ∑ i∈(activePositions (D (g+j)) (V (g+j))).filter (fun i=>Q.cuts.cut k.val≤ i.val ∧ i.val < Q.cuts.cut (k.val+1)),f (g+j) i)) at hh'
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,div_eq_mul_inv,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,← Nat.cast_sum] at hh'
    rw [Q.cuts.sum_active_cells,Q.sumMarkCount hD hV,hstep j hj,hweight] at hh'
    simpa only [div_eq_mul_inv,mul_add,a,m,D,V,G] using hh'
  have hgrades (u : ℕ) (hu : u < q) :
      (∑ j∈Finset.range G,∑ k : Fin Q.blocks,(Q.block k).Uraw u (g+j) s (H k))≤
      (h:F)*((G:F)*(a:F)+(2*(G:F)+1)*(L:F)*(m:F))/(s:F)^2+
        ∑ j∈Finset.range G,∑ i∈activePositions (D (g+j)) (V (g+j)),f (g+j) i := by
    have hh' := Finset.sum_le_sum (s:=Finset.range G) (fun j hj=>hblock u j hu (Finset.mem_range.mp hj))
    simp only [div_eq_mul_inv,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Nat.cast_sum] at hh'
    have he : (∑ j∈Finset.range G,windowMarks D V (g+j) (g+j+1))=m := by
      unfold windowMarks
      rw [Finset.sum_add_distrib]
      have Htel (f' : ℕ→ℕ) (hf' : Monotone f') :
          (∑ j∈Finset.range G,(f' (g+j+1)-f' (g+j)))=f' (g+G)-f' g := by
        have hx := rank_window_telescope f' hf' g 1 G
        simpa only [mul_one,Nat.add_assoc] using hx
      rw [Htel (fun j=>finrank K (D j)) (fun _ _ h=>Submodule.finrank_mono (hD h)),
          Htel (fun j=>finrank K (V j)) (fun _ _ h=>Submodule.finrank_mono (hV h))]
      rfl
    rw [he] at hh'
    refine hh'.trans_eq ?_
    ring
  have hu := Finset.sum_le_sum (s:=Finset.range q) (fun u hu=>hgrades u (Finset.mem_range.mp hu))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hu
  change Q.Uraw H/(q:F)≤2*(h:F)*(G:F)+(m:F)/(h:F)+
    ∑ j∈Finset.range G,∑ i∈activePositions (D (g+j)) (V (g+j)),f (g+j) i
  apply (div_le_iff₀ hq).mpr
  refine hu.trans ?_
  rw [mul_comm _ (q:F)]
  apply mul_le_mul_of_nonneg_left _ hq.le
  have ha : (a:F)≤2*(s:F)^2 := by exact_mod_cast hm
  have hc : (h:F)*(h:F)*(h:F)*(2*(G:F)+1)≤(s:F) := by exact_mod_cast hscale
  have hcoeff : (h:F)*(2*(G:F)+1)*(L:F)/(s:F)^2≤1/(h:F) := by
    apply (le_div_iff₀ hhp).mpr
    rw [show (h:F)*(2*(G:F)+1)*(L:F)/(s:F)^2*(h:F)=((h:F)*(2*(G:F)+1)*(L:F)*(h:F))/(s:F)^2 by ring]
    apply (div_le_iff₀ (sq_pos_of_pos hsp)).mpr
    have hL : (L:F)=(h:F)*(s:F) := by exact_mod_cast (show L=h*s from rfl)
    rw [hL]
    calc
      _ = (h:F)*(h:F)*(h:F)*(2*(G:F)+1)*(s:F) := by ring
      _ ≤ _ := by simpa only [one_mul,pow_two] using mul_le_mul_of_nonneg_right hc hsp.le
  have hmain : (h:F)*(G:F)*(a:F)/(s:F)^2≤2*(h:F)*(G:F) := by
    apply (div_le_iff₀ (sq_pos_of_pos hsp)).mpr
    calc
      _≤(h:F)*(G:F)*(2*(s:F)^2) := mul_le_mul_of_nonneg_left ha (mul_nonneg hhp.le (Nat.cast_nonneg _))
      _=_ := by ring
  calc
    _=(h:F)*(G:F)*(a:F)/(s:F)^2+((h:F)*(2*(G:F)+1)*(L:F)/(s:F)^2)*(m:F)+
      ∑ j∈Finset.range G,∑ i∈activePositions (D (g+j)) (V (g+j)),f (g+j) i := by ring
    _≤2*(h:F)*(G:F)+(1/(h:F))*(m:F)+∑ j∈Finset.range G,∑ i∈activePositions (D (g+j)) (V (g+j)),f (g+j) i :=
      add_le_add_left (add_le_add hmain (mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg m))) _
    _=_ := by ring

end
end RKResearch.Certified.Graded.Chronological
