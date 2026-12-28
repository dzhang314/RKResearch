module
public import RKCert.ReviewedNative.Chronological.PaidTableauFlags
import Mathlib.Order.Interval.Finset.Nat

@[expose] public section
namespace RKResearch.Certified.Graded.Chronological
open scoped Classical
noncomputable section

variable {m N : ℕ}

/-- A finite mark histogram, before any choice of normalization. -/
def nearMarks (r : Fin m→ℕ) (R x : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun i=>r i≤x+R ∧ x≤ r i+R)

def outerLeftMarks (r : Fin m→ℕ) (R x : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun i=>r i+R < x)

def outerRightMarks (r : Fin m→ℕ) (R x : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun i=>x+R < r i)

def broadLeftMarks (r : Fin m→ℕ) (R x : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun i=>r i≤x+R)

def broadRightMarks (r : Fin m→ℕ) (R x : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun i=>x≤ r i+R)

theorem broadLeft_card_le (r : Fin m→ℕ) (R₀ R₁ x : ℕ) (hR : R₀≤R₁) :
    (broadLeftMarks r R₀ x).card≤(outerLeftMarks r R₁ x).card+(nearMarks r R₁ x).card := by
  have h : broadLeftMarks r R₀ x⊆outerLeftMarks r R₁ x∪nearMarks r R₁ x := by
    intro i hi
    simp only [broadLeftMarks,outerLeftMarks,nearMarks,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union] at hi ⊢
    omega
  exact (Finset.card_le_card h).trans (Finset.card_union_le _ _)

theorem broadRight_card_le (r : Fin m→ℕ) (R₀ R₁ x : ℕ) (hR : R₀≤R₁) :
    (broadRightMarks r R₀ x).card≤(outerRightMarks r R₁ x).card+(nearMarks r R₁ x).card := by
  have h : broadRightMarks r R₀ x⊆outerRightMarks r R₁ x∪nearMarks r R₁ x := by
    intro i hi
    simp only [broadRightMarks,outerRightMarks,nearMarks,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union] at hi ⊢
    omega
  exact (Finset.card_le_card h).trans (Finset.card_union_le _ _)

theorem broadRank_min_le (r : Fin m→ℕ) (R₀ R₁ x : ℕ) (hR : R₀≤R₁) :
    min (broadLeftMarks r R₀ x).card (broadRightMarks r R₀ x).card≤
      min (outerLeftMarks r R₁ x).card (outerRightMarks r R₁ x).card+(nearMarks r R₁ x).card := by
  have hl := broadLeft_card_le r R₀ R₁ x hR
  have hr := broadRight_card_le r R₀ R₁ x hR
  omega

/-- A mark can be within a grid radius R of at most 2R+1 grid sites.
Neither distinct ranks nor an interior point assumption is needed. -/
theorem nearGrid_card_le (r R N : ℕ) :
    ((Finset.univ : Finset (Fin N)).filter (fun x=>r≤ x.val+R ∧ x.val≤ r+R)).card≤2*R+1 := by
  let S := (Finset.univ : Finset (Fin N)).filter (fun x=>r≤ x.val+R ∧ x.val≤ r+R)
  have hi : (S.image Fin.val)⊆Finset.Icc (r-R) (r+R) := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Icc] at hx ⊢
    omega
  rw [← Finset.card_image_of_injective S Fin.val_injective]
  apply (Finset.card_le_card hi).trans
  rw [Nat.card_Icc]
  omega

theorem nearMarks_sum_le (r : Fin m→ℕ) (R N : ℕ) :
    (∑ x : Fin N,(nearMarks r R x.val).card)≤(2*R+1)*m := by
  simp only [nearMarks,Finset.card_filter]
  rw [Finset.sum_comm]
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i : Fin m=>fun _=>
    nearGrid_card_le (r i) R N)
  simp only [Finset.card_filter] at h
  refine h.trans_eq ?_
  simp [Nat.mul_comm]

/-- Finite-grid replacement of the smoothed distribution integral
in the U-sum: after dividing by total weight, the ratio exceeds
one by at most the local near-mark mass divided by the regularizer. -/
theorem smoothing_ratio {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (r : Fin m→ℕ) (R₀ R₁ x : ℕ) (hR : R₀≤R₁) (η S : F) (hη : 0<η) (hS : 0<S) :
    ((min (broadLeftMarks r R₀ x).card (broadRightMarks r R₀ x).card : ℕ):F)/
      (η*S+((min (outerLeftMarks r R₁ x).card (outerRightMarks r R₁ x).card : ℕ):F))≤
      1+((nearMarks r R₁ x).card:F)/(η*S) := by
  let l : F := (min (broadLeftMarks r R₀ x).card (broadRightMarks r R₀ x).card:ℕ)
  let d : F := (min (outerLeftMarks r R₁ x).card (outerRightMarks r R₁ x).card:ℕ)
  let w : F := (nearMarks r R₁ x).card
  have h : l≤d+w := by
    dsimp [l,d,w]
    exact_mod_cast broadRank_min_le r R₀ R₁ x hR
  have hd : 0≤d := Nat.cast_nonneg _
  have hw : 0≤w := Nat.cast_nonneg _
  have hpos : 0<η*S := mul_pos hη hS
  have hpos' : 0<η*S+d := add_pos_of_pos_of_nonneg hpos hd
  change l/(η*S+d)≤1+w/(η*S)
  have h₁ := div_le_div_of_nonneg_right h hpos'.le
  rw [add_div] at h₁
  refine h₁.trans (add_le_add ?_ ?_)
  · apply (div_le_iff₀ hpos').mpr
    rw [one_mul]
    exact le_add_of_nonneg_left hpos.le
  · exact div_le_div_of_nonneg_left hw hpos (le_add_of_nonneg_right hd)

/-- The discrete smoothing cost is linear in total marks and the
grid width, so it survives taking a common exact rational mesh. -/
theorem smoothing_grid_sum {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (r : Fin m→ℕ) (R₀ R₁ N : ℕ) (hR : R₀≤R₁) (η S : F) (hη : 0<η) (hS : 0<S) :
    (∑ x : Fin N,((min (broadLeftMarks r R₀ x.val).card (broadRightMarks r R₀ x.val).card : ℕ):F)/
      (η*S+((min (outerLeftMarks r R₁ x.val).card (outerRightMarks r R₁ x.val).card : ℕ):F)))≤
      (N:F)+((2*R₁+1:ℕ):F)*(m:F)/(η*S) := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun x : Fin N=>fun _=>smoothing_ratio r R₀ R₁ x.val hR η S hη hS)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  simp only [div_eq_mul_inv,← Finset.sum_mul,← Nat.cast_sum] at h
  rw [← div_eq_mul_inv] at h
  have hc : ((∑ x : Fin N,(nearMarks r R₁ x.val).card : ℕ):F)≤((2*R₁+1:ℕ):F)*(m:F) := by
    exact_mod_cast nearMarks_sum_le r R₁ N
  simpa only [div_eq_mul_inv] using h.trans (add_le_add_right (div_le_div_of_nonneg_right hc (mul_pos hη hS).le) (N:F))


/-- Marks are partitioned by their actual step; arbitrary kinds can
be removed from the fiber without increasing its total cardinality. -/
theorem sum_filtered_mark_fibers_le {g : ℕ} (S : Finset (Fin m)) (step : Fin m→Fin g)
    (keep : Fin m→Prop) [DecidablePred keep] :
    (∑ j : Fin g,(S.filter (fun i=>step i=j ∧ keep i)).card)≤S.card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have h : ∀ i : Fin m,(∑ j : Fin g,if step i=j ∧ keep i then 1 else 0)≤1 := by
    intro i
    rw [Finset.sum_eq_single (step i)]
    · split <;> omega
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  have hh := Finset.sum_le_sum (s:=S) (fun i _=>h i)
  simpa using hh

def stepBroadLeft (r : Fin m→ℕ) {g : ℕ} (step : Fin m→Fin g) (isD : Fin m→Bool)
    (j : Fin g) (R x : ℕ) : ℕ :=
  ((broadLeftMarks r R x).filter (fun i=>step i=j ∧ isD i=true)).card

def stepBroadRight (r : Fin m→ℕ) {g : ℕ} (step : Fin m→Fin g) (isD : Fin m→Bool)
    (j : Fin g) (R x : ℕ) : ℕ :=
  ((broadRightMarks r R x).filter (fun i=>step i=j ∧ isD i=false)).card

theorem stepBroad_min_sum_le (r : Fin m→ℕ) {g : ℕ} (step : Fin m→Fin g) (isD : Fin m→Bool)
    (R x : ℕ) :
    (∑ j : Fin g,min (stepBroadLeft r step isD j R x) (stepBroadRight r step isD j R x))≤
      min (broadLeftMarks r R x).card (broadRightMarks r R x).card := by
  apply le_min
  · exact (Finset.sum_le_sum (fun _ _=>min_le_left _ _)).trans
      (sum_filtered_mark_fibers_le (broadLeftMarks r R x) step (fun i=>isD i=true))
  · exact (Finset.sum_le_sum (fun _ _=>min_le_right _ _)).trans
      (sum_filtered_mark_fibers_le (broadRightMarks r R x) step (fun i=>isD i=false))

/-- Summing the per-step left/right minimum can only reduce the
global smoothed bound. This is the finite-grid U-sum inequality. -/
theorem smoothing_step_grid_sum {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {g : ℕ} (r : Fin m→ℕ) (step : Fin m→Fin g) (isD : Fin m→Bool)
    (R₀ R₁ N : ℕ) (hR : R₀≤R₁) (η S : F) (hη : 0<η) (hS : 0<S) :
    (∑ x : Fin N,∑ j : Fin g,((min (stepBroadLeft r step isD j R₀ x.val)
        (stepBroadRight r step isD j R₀ x.val):ℕ):F)/
      (η*S+((min (outerLeftMarks r R₁ x.val).card (outerRightMarks r R₁ x.val).card : ℕ):F)))≤
      (N:F)+((2*R₁+1:ℕ):F)*(m:F)/(η*S) := by
  refine (Finset.sum_le_sum (fun x _=>?_)).trans (smoothing_grid_sum r R₀ R₁ N hR η S hη hS)
  let d : F := η*S+((min (outerLeftMarks r R₁ x.val).card (outerRightMarks r R₁ x.val).card : ℕ):F)
  have hd : 0≤d := add_nonneg (mul_nonneg hη.le hS.le) (Nat.cast_nonneg _)
  change (∑ j : Fin g,((min (stepBroadLeft r step isD j R₀ x.val) (stepBroadRight r step isD j R₀ x.val):ℕ):F)/d)≤
    ((min (broadLeftMarks r R₀ x.val).card (broadRightMarks r R₀ x.val).card : ℕ):F)/d
  simp only [div_eq_mul_inv,← Finset.sum_mul,← Nat.cast_sum]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hd)
  exact_mod_cast stepBroad_min_sum_le r step isD R₀ x.val


/-- When the grid representative is within L of a right-endpoint
sample, broadening numerator sets by L and narrowing denominator
sets by L can only increase its ratio. -/
theorem smoothing_sample_to_grid {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {g : ℕ} (r : Fin m→ℕ) (step : Fin m→Fin g) (isD : Fin m→Bool)
    (j : Fin g) (x sample L R : ℕ) (hlo : x≤sample) (hhi : sample≤x+L)
    (η S : F) (hη : 0<η) (hS : 0<S) :
    ((min (stepBroadLeft r step isD j 0 sample) (stepBroadRight r step isD j 0 sample):ℕ):F)/
      (η*S+((min (outerLeftMarks r R sample).card (outerRightMarks r R sample).card : ℕ):F))≤
    ((min (stepBroadLeft r step isD j L x) (stepBroadRight r step isD j L x):ℕ):F)/
      (η*S+((min (outerLeftMarks r (R+L) x).card (outerRightMarks r (R+L) x).card : ℕ):F)) := by
  have hbl : stepBroadLeft r step isD j 0 sample≤stepBroadLeft r step isD j L x := by
    apply Finset.card_le_card
    intro i hi
    simp only [stepBroadLeft,broadLeftMarks,Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
    exact ⟨by omega,hi.2⟩
  have hbr : stepBroadRight r step isD j 0 sample≤stepBroadRight r step isD j L x := by
    apply Finset.card_le_card
    intro i hi
    simp only [stepBroadRight,broadRightMarks,Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
    exact ⟨by omega,hi.2⟩
  have hol : (outerLeftMarks r (R+L) x).card≤(outerLeftMarks r R sample).card := by
    apply Finset.card_le_card
    intro i hi
    simp only [outerLeftMarks,Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
    omega
  have hor : (outerRightMarks r (R+L) x).card≤(outerRightMarks r R sample).card := by
    apply Finset.card_le_card
    intro i hi
    simp only [outerRightMarks,Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
    omega
  have hn : ((min (stepBroadLeft r step isD j 0 sample) (stepBroadRight r step isD j 0 sample):ℕ):F)≤
    ((min (stepBroadLeft r step isD j L x) (stepBroadRight r step isD j L x):ℕ):F) := by
    exact_mod_cast min_le_min hbl hbr
  have hd : ((min (outerLeftMarks r (R+L) x).card (outerRightMarks r (R+L) x).card : ℕ):F)≤
    ((min (outerLeftMarks r R sample).card (outerRightMarks r R sample).card : ℕ):F) := by
    exact_mod_cast min_le_min hol hor
  refine (div_le_div_of_nonneg_right hn (add_nonneg (mul_nonneg hη.le hS.le) (Nat.cast_nonneg _))).trans ?_
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (add_pos_of_pos_of_nonneg (mul_pos hη hS) (Nat.cast_nonneg _)) (add_le_add_right hd _)


def meshEquiv (d L N : ℕ) (hN : d*L=N) : Fin d×Fin L≃Fin N :=
  finProdFinEquiv.trans (finCongr hN)

theorem mesh_point_range (d L N : ℕ) (hN : d*L=N) (x : Fin N) :
    let i := (meshEquiv d L N hN).symm x
    x.val≤(i.1.val+1)*L ∧ (i.1.val+1)*L≤x.val+L := by
  let e := meshEquiv d L N hN
  let i := e.symm x
  have he : (e i).val=x.val := congrArg Fin.val (e.apply_symm_apply x)
  change i.2.val+L*i.1.val=x.val at he
  have hi := i.2.isLt
  change x.val≤(i.1.val+1)*L ∧ (i.1.val+1)*L≤x.val+L
  rw [Nat.add_mul,one_mul,Nat.mul_comm i.1.val L]
  omega

theorem mesh_replicate_sum {F : Type*} [Field F] (d L N : ℕ) (hN : d*L=N)
    (f : Fin d→F) :
    (L:F)*(∑ i,f i)=∑ x : Fin N,f ((meshEquiv d L N hN).symm x).1 := by
  let e := meshEquiv d L N hN
  rw [← Fintype.sum_equiv e (fun i=>f i.1) (fun x=>f (e.symm x).1) (fun i=>by rw [e.symm_apply_apply])]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.mul_sum]

/-- Replicating every active-rank sample on a single common multiple
mesh gives the discrete U bound, with no integral approximation. -/
theorem smoothing_common_mesh_sum {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {g : ℕ} (r : Fin m→ℕ) (step : Fin m→Fin g) (isD : Fin m→Bool)
    (d L : Fin g→ℕ) (N Lmax R : ℕ) (hN : ∀ j,d j*L j=N) (hL : ∀ j,L j≤Lmax)
    (η S : F) (hη : 0<η) (hS : 0<S) :
    (∑ j : Fin g,(L j:F)*(∑ i : Fin (d j),
      ((min (stepBroadLeft r step isD j 0 ((i.val+1)*L j))
        (stepBroadRight r step isD j 0 ((i.val+1)*L j)):ℕ):F)/
      (η*S+((min (outerLeftMarks r R ((i.val+1)*L j)).card
        (outerRightMarks r R ((i.val+1)*L j)).card : ℕ):F))))≤
      (N:F)+((2*(R+Lmax)+1:ℕ):F)*(m:F)/(η*S) := by
  let f (j : Fin g) (i : Fin (d j)) : F :=
      ((min (stepBroadLeft r step isD j 0 ((i.val+1)*L j))
        (stepBroadRight r step isD j 0 ((i.val+1)*L j)):ℕ):F)/
      (η*S+((min (outerLeftMarks r R ((i.val+1)*L j)).card
        (outerRightMarks r R ((i.val+1)*L j)).card : ℕ):F))
  let q (j : Fin g) (x : Fin N) : F :=
      ((min (stepBroadLeft r step isD j Lmax x.val)
        (stepBroadRight r step isD j Lmax x.val):ℕ):F)/
      (η*S+((min (outerLeftMarks r (R+Lmax) x.val).card
        (outerRightMarks r (R+Lmax) x.val).card : ℕ):F))
  change (∑ j,(L j:F)*(∑ i,f j i))≤_
  have he (j : Fin g) : (L j:F)*(∑ i,f j i)≤∑ x,q j x := by
    rw [mesh_replicate_sum (d j) (L j) N (hN j)]
    apply Finset.sum_le_sum
    intro x _
    have hr := mesh_point_range (d j) (L j) N (hN j) x
    exact smoothing_sample_to_grid r step isD j x.val _ Lmax R hr.1
      (hr.2.trans (Nat.add_le_add_left (hL j) x.val)) η S hη hS
  refine (Finset.sum_le_sum (fun j _=>he j)).trans ?_
  rw [Finset.sum_comm]
  exact smoothing_step_grid_sum r step isD Lmax (R+Lmax) N (by omega) η S hη hS


theorem mesh_exists {g : ℕ} (d : Fin g→ℕ) (hd : ∀ j,0 < d j) (M : ℕ) (hM : 0 < M) :
    ∃ N : ℕ, M≤N ∧ 0 < N ∧ ∃ L : Fin g→ℕ,∀ j,d j*L j=N := by
  let P := ∏ j,d j
  have hp' (T : Finset (Fin g)) : 0 < ∏ j∈T,d j := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert j T hj ih =>
      rw [Finset.prod_insert hj]
      exact Nat.mul_pos (hd j) ih
  have hp : 0 < P := hp' Finset.univ
  let N := M*P
  have hn : 0 < N := Nat.mul_pos hM hp
  have hmn : M≤N := by dsimp [N]; exact Nat.le_mul_of_pos_right M hp
  have hdiv (j : Fin g) : d j∣N :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem d (Finset.mem_univ j)) M
  exact ⟨N,hmn,hn,fun j=>N/d j,fun j=>Nat.mul_div_cancel' (hdiv j)⟩

/-- Divide the common-mesh estimate by its cardinality, recovering
the original sample averages rather than the replicated sums. -/
theorem smoothing_common_mesh_average {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {g : ℕ} (r : Fin m→ℕ) (step : Fin m→Fin g) (isD : Fin m→Bool)
    (d L : Fin g→ℕ) (N Lmax R : ℕ) (hN : ∀ j,d j*L j=N) (hL : ∀ j,L j≤Lmax)
    (hn : 0 < N) (η S : F) (hη : 0<η) (hS : 0<S) :
    (∑ j : Fin g,(∑ i : Fin (d j),
      ((min (stepBroadLeft r step isD j 0 ((i.val+1)*L j))
        (stepBroadRight r step isD j 0 ((i.val+1)*L j)):ℕ):F)/
      (η*S+((min (outerLeftMarks r R ((i.val+1)*L j)).card
        (outerRightMarks r R ((i.val+1)*L j)).card : ℕ):F)))/(d j:F))≤
      1+((2*(R+Lmax)+1:ℕ):F)*(m:F)/(η*S*(N:F)) := by
  let f (j : Fin g) : F := ∑ i : Fin (d j),
      ((min (stepBroadLeft r step isD j 0 ((i.val+1)*L j))
        (stepBroadRight r step isD j 0 ((i.val+1)*L j)):ℕ):F)/
      (η*S+((min (outerLeftMarks r R ((i.val+1)*L j)).card
        (outerRightMarks r R ((i.val+1)*L j)).card : ℕ):F))
  have hc := smoothing_common_mesh_sum r step isD d L N Lmax R hN hL η S hη hS
  change (∑ j,(L j:F)*f j)≤_ at hc
  have hpos : 0 < (N:F) := Nat.cast_pos.mpr hn
  have hd (j : Fin g) : 0 < (d j:F) := by
    apply Nat.cast_pos.mpr
    by_contra hz
    have : d j=0 := by omega
    have hhj := hN j
    rw [this,zero_mul] at hhj
    exact (Nat.ne_of_gt hn) hhj.symm
  have he (j : Fin g) : (L j:F)*f j/(N:F)=f j/(d j:F) := by
    apply (eq_div_iff (ne_of_gt (hd j))).mpr
    have hcast : (d j:F)*(L j:F)=(N:F) := by exact_mod_cast hN j
    calc
      _ = ((d j:F)*(L j:F)*f j)/(N:F) := by ring
      _ = f j := by rw [hcast,mul_comm (N:F),mul_div_cancel_right₀ _ hpos.ne']
  have hh := div_le_div_of_nonneg_right hc hpos.le
  rw [add_div,div_self hpos.ne',div_div] at hh
  have hsum : (∑ j,(L j:F)*f j)/(N:F)=∑ j,f j/(d j:F) := by
    simp only [div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    simpa only [div_eq_mul_inv] using he j
  rw [hsum] at hh
  exact hh

end
end RKResearch.Certified.Graded.Chronological
