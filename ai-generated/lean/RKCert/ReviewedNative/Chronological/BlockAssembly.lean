module
public import RKCert.ReviewedNative.Chronological.GoodRuns

@[expose] public section
namespace RKResearch.Certified.Graded.Chronological
open Module Matrix
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {n c w : ℕ}

/-- Consecutive subcells in a shifted physical block, retaining
literal cut positions after subtracting the start of the run. -/
def PhysicalCuts.shiftedRun (P : PhysicalCuts w c) (a r s : ℕ) (hrs : r≤s) (hsc : s≤c) :
    PhysicalCuts (a+P.cut s-(a+P.cut r)) (s-r) :=
  { cut := fun k=>P.cut (min (r+k) s)-P.cut r
    mono := fun _ _ h=>Nat.sub_le_sub_right (P.mono (min_le_min (Nat.add_le_add_left h r) le_rfl)) _
    first := by simp [min_eq_left hrs]
    last := by rw [show r+(s-r)=s by omega,min_self,Nat.add_sub_add_left] }

theorem PhysicalCuts.shiftedRun_cut (P : PhysicalCuts w c) (a r s : ℕ) (hrs : r≤s) (hsc : s≤c)
    (k : ℕ) (hk : k≤s-r) :
    (a+P.cut r)+(P.shiftedRun a r s hrs hsc).cut k=a+P.cut (r+k) := by
  have h := P.restrict_cut r s hrs hsc k hk
  change P.cut r+(P.cut (min (r+k) s)-P.cut r)=_ at h
  change a+P.cut r+(P.cut (min (r+k) s)-P.cut r)=_
  rw [Nat.add_assoc,h]

def runNumerator (D V : ℕ→Submodule K (Fin n→K)) (a e g₀ j g₁ : ℕ) : ℕ :=
  min ((activePositions (D j) (V j)).filter (fun i=>a≤ i.val ∧ i.val < e)).card
      ((activePositions (D g₀) (V g₀)).filter (fun i=>a≤ i.val ∧ i.val < e)).card
    -2*sectionMarkCount D V a e g₀ g₁

def runDenominator (D V : ℕ→Submodule K (Fin n→K)) (a e g₀ j g₁ : ℕ) : ℕ :=
  1+markImbalance D V j e+2*sectionMarkCount D V a e g₀ g₁

theorem runDenominator_pos (D V : ℕ→Submodule K (Fin n→K)) (a e g₀ j g₁ : ℕ) :
    0 < runDenominator D V a e g₀ j g₁ := by unfold runDenominator; omega

/-- The paid run bound for consecutive good cells in an actual
physical block; each input fee and witness belongs to its original
cell, so no fresh local fee is introduced in the run. -/
theorem paidWord_consecutive_good_run {p : ℕ} {A : Matrix (Fin n) (Fin n) K} {b : Fin n→K}
    (h : RKResearch.Certified.Graded.HasACWordOrder p A b) (hA : A.IsLowerTriangular)
    (a : ℕ) (ha : a+w≤n) (P : PhysicalCuts w c)
    (g₀ j g₁ T : ℕ) (hle : g₀≤j) (hlt : j < g₁) (hp : j+1<p) (hT : 27<T)
    (τ fee : ℕ→ℕ) (hstart : ∀ k < c,g₀≤τ k) (hend : ∀ k < c,τ k+T≤g₁)
    (hsep : ∀ k l,k < l→l < c→τ k+T+2≤τ l)
    (hfee : ∀ k < c,(T-27)*fee k≤sectionMarkCount (paidWordDefect A b p) (acWordSpace A)
        (a+P.cut k) (a+P.cut (k+1)) (τ k) (τ k+T))
    (r s : ℕ) (hrs : r≤s) (hsc : s≤c) (hpaid : c+1≤p)
    (hgood : ∀ k,r≤k→k < s→fee k≤1)
    (hW : ∀ k,r≤k→k < s→∃ W : PaidCellWitness (p:=p) A b (a+P.cut k) (a+P.cut (k+1)) (τ k) T,W.fee=fee k) :
    runNumerator (paidWordDefect A b p) (acWordSpace A) (a+P.cut r) (a+P.cut s) g₀ j g₁≤
      (2+∑ k∈Finset.Ico r s,fee k)*runDenominator (paidWordDefect A b p) (acWordSpace A)
        (a+P.cut r) (a+P.cut s) g₀ j g₁ := by
  let ar := a+P.cut r
  let er := a+P.cut s
  let Q := P.shiftedRun a r s hrs hsc
  have her : er≤n := by
    have hh := P.mono hsc
    rw [P.last] at hh
    change a+P.cut s≤n
    omega
  have har : ar≤er := Nat.add_le_add_left (P.mono hrs) a
  have hlo (k : Fin (s-r)) : ar+Q.partition.lo k=a+P.cut (r+k.val) :=
    P.shiftedRun_cut a r s hrs hsc k.val k.isLt.le
  have hhi (k : Fin (s-r)) : ar+Q.partition.hi k=a+P.cut (r+k.val+1) := by
    exact P.shiftedRun_cut a r s hrs hsc (k.val+1) (by have := k.isLt; omega)
  have hklo (k : Fin (s-r)) : r≤r+k.val := by omega
  have hkhi (k : Fin (s-r)) : r+k.val < s := by have := k.isLt; omega
  have hw : ∀ k : Fin (s-r),∃ W : PaidCellWitness (p:=p) A b
      (ar+Q.partition.lo k) (ar+Q.partition.hi k) (τ (r+k.val)) T,W.fee=fee (r+k.val) := by
    intro k
    rw [hlo,hhi]
    exact hW _ (hklo k) (hkhi k)
  choose W hW' using hw
  have hr := paidWord_good_run_rate h hA ar er her har Q.partition Q.partition_hi_le Q.partition_lo_le_hi
    g₀ j g₁ T hle hlt hp hT (fun k=>τ (r+k.val))
    (fun k=>hstart _ (by have := hkhi k; omega)) (fun k=>hend _ (by have := hkhi k; omega))
    (fun k l hkl=>hsep _ _ (Nat.add_lt_add_left hkl r) (by have := hkhi l; omega)) W
    (fun k=>by rw [hW',hlo,hhi]; exact hfee _ (by have := hkhi k; omega))
    (fun k=>by rw [hW']; exact hgood _ (hklo k) (hkhi k)) (by omega)
  have hsum : (∑ k : Fin (s-r),(W k).fee)=∑ k∈Finset.Ico r s,fee k := by
    simp only [hW']
    rw [Finset.sum_Ico_eq_sum_range,← Fin.sum_univ_eq_sum_range]
  dsimp only at hr
  rw [hsum] at hr
  exact hr

/-- Full block fee inequality after omitting the cells whose fee is
two. Maximal good runs are constructed from the original cell fees. -/
theorem paidWord_block_fee {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {p : ℕ} {A : Matrix (Fin n) (Fin n) K} {b : Fin n→K}
    (h : RKResearch.Certified.Graded.HasACWordOrder p A b) (hA : A.IsLowerTriangular)
    (a : ℕ) (ha : a+w≤n) (P : PhysicalCuts w c)
    (g₀ j g₁ T : ℕ) (hle : g₀≤j) (hlt : j < g₁) (hp : j+1<p) (hT : 27<T)
    (τ fee : ℕ→ℕ) (hstart : ∀ k < c,g₀≤τ k) (hend : ∀ k < c,τ k+T≤g₁)
    (hsep : ∀ k l,k < l→l < c→τ k+T+2≤τ l)
    (hfee : ∀ k < c,(T-27)*fee k≤sectionMarkCount (paidWordDefect A b p) (acWordSpace A)
        (a+P.cut k) (a+P.cut (k+1)) (τ k) (τ k+T))
    (hpaid : c+1≤p) (hcap : ∀ k < c,fee k≤2)
    (hW : ∀ k < c,fee k≤1→∃ W : PaidCellWitness (p:=p) A b (a+P.cut k) (a+P.cut (k+1)) (τ k) T,W.fee=fee k) :
    let D := paidWordDefect A b p
    let V := acWordSpace A
    let good := fun k=>fee k≤1
    (∑ i∈runStarts c good,(runNumerator D V (a+P.cut i) (a+P.cut (runEnd c good i)) g₀ j g₁:F)/
      (runDenominator D V (a+P.cut i) (a+P.cut (runEnd c good i)) g₀ j g₁:F))
      ≤2+∑ k∈Finset.range c,(fee k:F) := by
  let good := fun k=>fee k≤1
  let D := paidWordDefect A b p
  let V := acWordSpace A
  let cost (i : ℕ) : F := (runNumerator D V (a+P.cut i) (a+P.cut (runEnd c good i)) g₀ j g₁:F)/
    (runDenominator D V (a+P.cut i) (a+P.cut (runEnd c good i)) g₀ j g₁:F)
  change (∑ i∈runStarts c good,cost i)≤_
  apply block_run_fee_budget c good fee cost
  · intro k hk ho
    have he := hcap k hk
    change ¬fee k≤1 at ho
    omega
  · intro i hi
    let s := runEnd c good i
    have hrs := (runEnd_spec c good i).1
    have hsc := runEnd_le c good i ((mem_runStarts c good i).mp hi).1.le
    have hg (k : ℕ) (hk : i≤ k) (hks : k < s) : good k :=
      (runEnd_good c good i k hk hks).2
    have hh := paidWord_consecutive_good_run h hA a ha P g₀ j g₁ T hle hlt hp hT τ fee hstart hend hsep hfee
      i s hrs hsc hpaid hg (fun k hk hks=>hW k (by omega) (hg k hk hks))
    have hpos := runDenominator_pos D V (a+P.cut i) (a+P.cut s) g₀ j g₁
    have hpos' : 0 < (runDenominator D V (a+P.cut i) (a+P.cut s) g₀ j g₁:F) := Nat.cast_pos.mpr hpos
    change (runNumerator D V (a+P.cut i) (a+P.cut s) g₀ j g₁:F)/
      (runDenominator D V (a+P.cut i) (a+P.cut s) g₀ j g₁:F)≤_
    apply (div_le_iff₀ hpos').mpr
    exact_mod_cast hh


/-- Prefix differences telescope across any consecutive sequence of
physical cut cells, even when some cells are empty. -/
theorem cut_active_count_sum (P : PhysicalCuts w c) (a r s : ℕ) (hrs : r≤s)
    (S : Finset (Fin n)) :
    (∑ k∈Finset.Ico r s,(S.filter (fun i=>a+P.cut k≤ i.val ∧ i.val < a+P.cut (k+1))).card)=
      (S.filter (fun i=>a+P.cut r≤ i.val ∧ i.val < a+P.cut s)).card := by
  have he (i j : ℕ) (h : i≤j) :
      (S.filter (fun k=>a+P.cut i≤ k.val ∧ k.val < a+P.cut j)).card=
        prefixActive S (a+P.cut j)-prefixActive S (a+P.cut i) := by
    have hh := filter_prefix_increment_card S (a+P.cut i) (a+P.cut j) (Nat.add_le_add_left (P.mono h) a)
    change prefixActive S (a+P.cut i)+_ = prefixActive S (a+P.cut j) at hh
    omega
  rw [Finset.sum_Ico_eq_sum_range,he r s hrs]
  have hh := rank_window_telescope (fun j=>prefixActive S (a+P.cut j))
    (fun _ _ h=>prefixActive_mono S (Nat.add_le_add_left (P.mono h) a)) r 1 (s-r)
  simp only [mul_one,Nat.add_assoc] at hh
  rw [show r+(s-r)=s by omega] at hh
  rw [← hh]
  apply Finset.sum_congr rfl
  intro k _
  exact he (r+k) (r+(k+1)) (by omega)

theorem cut_sectionRank_sum (P : PhysicalCuts w c) (a r s : ℕ) (hrs : r≤s)
    (W : Submodule K (Fin n→K)) :
    (∑ k∈Finset.Ico r s,finrank K (sectionSpace W (a+P.cut k) (a+P.cut (k+1))))=
      finrank K (sectionSpace W (a+P.cut r) (a+P.cut s)) := by
  let f := fun j=>finrank K (W⊓naturalSuffix (a+P.cut j) : Submodule K (Fin n→K))
  have hf : Antitone f := fun _ _ h=>Submodule.finrank_mono (inf_le_inf_left W
    (naturalSuffix_antitone _ _ (Nat.add_le_add_left (P.mono h) a)))
  have he (i j : ℕ) (h : i≤j) :
      finrank K (sectionSpace W (a+P.cut i) (a+P.cut j))=f i-f j := by
    have hh := sectionSpace_rank W (a+P.cut i) (a+P.cut j) (Nat.add_le_add_left (P.mono h) a)
    change _+f j=f i at hh
    omega
  rw [Finset.sum_Ico_eq_sum_range,he r s hrs]
  have hh : ∀ q,(∑ k∈Finset.range q,(f (r+k)-f (r+k+1)))=f r-f (r+q) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Finset.sum_range_succ,ih]
      have h1 := hf (show r≤r+q from by omega)
      have h2 := hf (show r+q≤r+q+1 from by omega)
      rw [← Nat.add_assoc]
      omega
  rw [← show (∑ k∈Finset.range (s-r),(f (r+k)-f (r+k+1)))=f r-f s from by
    rw [hh,show r+(s-r)=s by omega]]
  apply Finset.sum_congr rfl
  intro k _
  exact he (r+k) (r+k+1) (by omega)

theorem cut_sectionMarks_sum (P : PhysicalCuts w c) (a r s : ℕ) (hrs : r≤s)
    (D V : ℕ→Submodule K (Fin n→K)) (hD : Monotone D) (hV : Monotone V) (g t : ℕ) (hgt : g≤t) :
    (∑ k∈Finset.Ico r s,sectionMarkCount D V (a+P.cut k) (a+P.cut (k+1)) g t)=
      sectionMarkCount D V (a+P.cut r) (a+P.cut s) g t := by
  unfold sectionMarkCount
  rw [Finset.sum_add_distrib,Finset.sum_tsub_distrib _ (fun k _=>Submodule.finrank_mono (sectionSpace_mono (hD hgt) _ _)),
    Finset.sum_tsub_distrib _ (fun k _=>Submodule.finrank_mono (sectionSpace_mono (hV hgt) _ _))]
  simp only [cut_sectionRank_sum P a r s hrs]

/-- The two dimensions of the actual schedule: over windows, fees
telescope within each cell; over cells, the physical mark counts
telescope across the block. -/
theorem block_schedule_fee_sum (P : PhysicalCuts w c) (a g T q G : ℕ)
    (D V : ℕ→Submodule K (Fin n→K)) (hD : Monotone D) (hV : Monotone V)
    (hfit : q*T+c*(T+2)≤G) (fee : ℕ→ℕ→ℕ)
    (hfee : ∀ u < q,∀ k < c,(T-27)*fee u k≤sectionMarkCount D V (a+P.cut k) (a+P.cut (k+1))
      (staggerStart g T u k) (staggerStart g T u k+T)) :
    (T-27)*(∑ u∈Finset.range q,∑ k∈Finset.range c,fee u k)≤sectionMarkCount D V a (a+w) g (g+G) := by
  rw [Finset.sum_comm,Finset.mul_sum]
  have hf (k : ℕ) (hk : k < c) :
      (T-27)*(∑ u∈Finset.range q,fee u k)≤sectionMarkCount D V (a+P.cut k) (a+P.cut (k+1)) g (g+G) := by
    let τ := g+k*(T+2)
    have hhi : τ+q*T≤g+G := by
      have hh := Nat.mul_le_mul_right (T+2) hk.le
      dsimp only [τ]
      omega
    apply section_window_fee_sum D V hD hV _ _ g (g+G) τ T q (by dsimp [τ]; omega) hhi
    intro u hu
    have hh := hfee u hu k hk
    have h1 : staggerStart g T u k=τ+u*T := by dsimp only [staggerStart,τ]; omega
    have h2 : staggerStart g T u k+T=τ+(u+1)*T := by rw [h1,Nat.add_mul,one_mul,Nat.add_assoc]
    simpa only [h1,Nat.add_mul,one_mul,Nat.add_assoc] using hh
  refine (Finset.sum_le_sum (fun k hk=>hf k (Finset.mem_range.mp hk))).trans_eq ?_
  have hc : Finset.Ico 0 c=Finset.range c := by ext i; simp
  rw [← hc,cut_sectionMarks_sum P a 0 c (Nat.zero_le _) D V hD hV g (g+G) (by omega),
    P.first,P.last,add_zero]

/-- Choose one fixed fee for each cell/window, then use it both for
the block inequality and for global fee accounting. -/
theorem paidWord_block_schedule {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {p : ℕ} {A : Matrix (Fin n) (Fin n) K} {b : Fin n→K}
    (h : RKResearch.Certified.Graded.HasACWordOrder p A b) (hA : A.IsLowerTriangular)
    (a : ℕ) (ha : a+w≤n) (P : PhysicalCuts w c)
    (g T q G : ℕ) (hT : 27<T) (hfit : q*T+c*(T+2)≤G) (hpaid : c+1≤p)
    (hp : g+G<p) :
    ∃ fee : ℕ→ℕ→ℕ,
      (∀ u < q,∀ k < c,fee u k≤2) ∧
      (T-27)*(∑ u∈Finset.range q,∑ k∈Finset.range c,fee u k)≤
        sectionMarkCount (paidWordDefect A b p) (acWordSpace A) a (a+w) g (g+G) ∧
      (∀ u < q,∀ j,g≤ j→j < g+G→
        let D := paidWordDefect A b p
        let V := acWordSpace A
        let good := fun k=>fee u k≤1
        (∑ i∈runStarts c good,(runNumerator D V (a+P.cut i) (a+P.cut (runEnd c good i)) g j (g+G):F)/
          (runDenominator D V (a+P.cut i) (a+P.cut (runEnd c good i)) g j (g+G):F))
          ≤2+∑ k∈Finset.range c,(fee u k:F)) := by
  have hlocal (u k : ℕ) := paidCellWitness_exists h hA (a+P.cut k) (a+P.cut (k+1))
    (staggerStart g T u k) T (Nat.add_le_add_left (P.mono (Nat.le_succ _)) a)
  choose fee hcap hfee hW using hlocal
  refine ⟨fee,fun u _ k _=>hcap u k,?_,?_⟩
  · exact block_schedule_fee_sum P a g T q G _ _ paidWordDefect_mono (fun _ _ h=>acWordSpace_mono A h) hfit fee
      (fun u _ k _=>hfee u k)
  · intro u hu j hj hj'
    apply paidWord_block_fee h hA a ha P g j (g+G) T hj hj' (by omega) hT
      (staggerStart g T u) (fee u)
    · intro k hk; unfold staggerStart; omega
    · intro k hk; exact staggerStart_fits g T u k q c G hu hk hfit
    · intro k l hk hl; exact staggerStart_separation g T u k l hk
    · intro k hk; exact hfee u k
    · exact hpaid
    · intro k hk; exact hcap u k
    · intro k hk hg
      exact (hW u k).resolve_left (by omega)


/-- The block numerator sum loses at most three copies of its mark
count and the active positions in omitted cells. -/
theorem block_numerator_lower (P : PhysicalCuts w c) (a g j t M : ℕ)
    (D V : ℕ→Submodule K (Fin n→K)) (hD : Monotone D) (hV : Monotone V) (hDV : ∀ i,D i≤V i)
    (hgj : g≤j) (hjt : j≤t) (good : ℕ→Prop)
    (hcap : ∀ k < c,((activePositions (D g) (V g)).filter
      (fun i=>a+P.cut k≤ i.val ∧ i.val < a+P.cut (k+1))).card≤M) :
    ((activePositions (D g) (V g)).filter (fun i=>a≤ i.val ∧ i.val < a+w)).card≤
      (∑ i∈runStarts c good,runNumerator D V (a+P.cut i) (a+P.cut (runEnd c good i)) g j t)+
      3*sectionMarkCount D V a (a+w) g t+M*((Finset.range c).filter (fun i=>¬good i)).card := by
  let f := fun k=>((activePositions (D g) (V g)).filter
     (fun i=>a+P.cut k≤ i.val ∧ i.val < a+P.cut (k+1))).card
  let m := fun k=>sectionMarkCount D V (a+P.cut k) (a+P.cut (k+1)) g t
  have hc : Finset.Ico 0 c=Finset.range c := by ext i; simp
  have hf : (∑ k∈Finset.range c,f k)=((activePositions (D g) (V g)).filter
      (fun i=>a≤ i.val ∧ i.val < a+w)).card := by
    rw [← hc]
    change (∑ k∈Finset.Ico 0 c,f k)=_
    dsimp only [f]
    rw [cut_active_count_sum P a 0 c (Nat.zero_le _) _ ,P.first,P.last,add_zero]
  have hm : (∑ k∈Finset.range c,m k)=sectionMarkCount D V a (a+w) g t := by
    rw [← hc]
    dsimp only [m]
    rw [cut_sectionMarks_sum P a 0 c (Nat.zero_le _) D V hD hV g t (hgj.trans hjt),P.first,P.last,add_zero]
  have hbad : (∑ k∈(Finset.range c).filter (fun k=>¬good k),f k)≤
      M*((Finset.range c).filter (fun i=>¬good i)).card := by
    have hh := Finset.sum_le_sum (s:=(Finset.range c).filter (fun k=>¬good k)) (fun k hk=>hcap k (Finset.mem_range.mp (Finset.mem_filter.mp hk).1))
    simpa only [f,Finset.sum_const,smul_eq_mul,Nat.mul_comm] using hh
  have hgood : (∑ k∈(Finset.range c).filter good,f k)≤
      (∑ i∈runStarts c good,runNumerator D V (a+P.cut i) (a+P.cut (runEnd c good i)) g j t)+
      3*(∑ k∈(Finset.range c).filter good,m k) := by
    rw [← sum_runCells c good f,← sum_runCells c good m,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    let s := runEnd c good i
    have hrs := (runEnd_spec c good i).1
    have hsc := runEnd_le c good i ((mem_runStarts c good i).mp hi).1.le
    change (∑ k∈Finset.Ico i s,f k)≤runNumerator D V (a+P.cut i) (a+P.cut s) g j t+
      3*(∑ k∈Finset.Ico i s,m k)
    dsimp only [f,m]
    rw [cut_active_count_sum P a i s hrs,cut_sectionMarks_sum P a i s hrs D V hD hV g t (hgj.trans hjt)]
    have hv := active_interval_variation D V hD hV hDV (a+P.cut i) (a+P.cut s) g j t
      (Nat.add_le_add_left (P.mono hrs) a) hgj hjt
    dsimp only [runNumerator] at hv ⊢
    omega
  have hmGood := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset good (Finset.range c)) (f:=m) (fun _ _ _=>Nat.zero_le _)
  have hs := Finset.sum_filter_add_sum_filter_not (Finset.range c) good f
  rw [hf] at hs
  rw [hm] at hmGood
  change (∑ k∈(Finset.range c).filter good,f k)+(∑ k∈(Finset.range c).filter (fun k=>¬good k),f k)=
    ((activePositions (D g) (V g)).filter (fun i=>a≤ i.val ∧ i.val < a+w)).card at hs
  omega

/-- The good-run numerator sum never exceeds either the initial or
current active population of the block. -/
theorem block_numerator_upper (P : PhysicalCuts w c) (a g j t : ℕ)
    (D V : ℕ→Submodule K (Fin n→K)) (good : ℕ→Prop) :
    (∑ i∈runStarts c good,runNumerator D V (a+P.cut i) (a+P.cut (runEnd c good i)) g j t)≤
      min ((activePositions (D g) (V g)).filter (fun i=>a≤ i.val ∧ i.val < a+w)).card
          ((activePositions (D j) (V j)).filter (fun i=>a≤ i.val ∧ i.val < a+w)).card := by
  have h (l : ℕ) (hl : l=g∨l=j) :
      (∑ i∈runStarts c good,runNumerator D V (a+P.cut i) (a+P.cut (runEnd c good i)) g j t)≤
        ((activePositions (D l) (V l)).filter (fun i=>a≤ i.val ∧ i.val < a+w)).card := by
    let f := fun k=>((activePositions (D l) (V l)).filter
      (fun i=>a+P.cut k≤ i.val ∧ i.val < a+P.cut (k+1))).card
    have hc : Finset.Ico 0 c=Finset.range c := by ext i; simp
    have hf : (∑ k∈Finset.range c,f k)=((activePositions (D l) (V l)).filter (fun i=>a≤ i.val ∧ i.val < a+w)).card := by
      rw [← hc]
      dsimp only [f]
      rw [cut_active_count_sum P a 0 c (Nat.zero_le _),P.first,P.last,add_zero]
    refine (Finset.sum_le_sum (g:=fun i=>∑ k∈runCells c good i,f k) (fun i hi=>?_)).trans ?_
    · let s := runEnd c good i
      have hrs := (runEnd_spec c good i).1
      change runNumerator D V _ _ _ _ _≤∑ k∈Finset.Ico i s,f k
      dsimp only [f]
      rw [cut_active_count_sum P a i s hrs]
      change runNumerator D V (a+P.cut i) (a+P.cut s) g j t≤_
      rcases hl with rfl|rfl <;> unfold runNumerator <;> omega
    · rw [sum_runCells c good f,← hf]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset good (Finset.range c)) (fun _ _ _=>Nat.zero_le _)
  exact le_min (h g (Or.inl rfl)) (h j (Or.inr rfl))

/-- No division by a possibly empty active population is necessary
in the endpoint-to-active-position averaging argument. -/
theorem run_endpoint_weighted_bound {p : ℕ} {A : Matrix (Fin n) (Fin n) K} {b : Fin n→K}
    (h : RKResearch.Certified.Graded.HasACWordOrder p A b)
    (a e g j t L : ℕ) (hj : j+1<p)
    (hL : runNumerator (paidWordDefect A b p) (acWordSpace A) a e g j t≤L) :
    let D := paidWordDefect A b p
    let V := acWordSpace A
    let S := (activePositions (D j) (V j)).filter (fun i=>a≤ i.val ∧ i.val < e)
    let M := ((birthPositions D j).filter (fun i=>a≤ i.val ∧ i.val < e)).card+
      ((birthPositions V j).filter (fun i=>a≤ i.val ∧ i.val < e)).card
    runNumerator D V a e g j t*markImbalance D V j e≤
      (∑ i∈S,markImbalance D V j (i.val+1))+L*M := by
  let D := paidWordDefect A b p
  let V := acWordSpace A
  let S := (activePositions (D j) (V j)).filter (fun i=>a≤ i.val ∧ i.val < e)
  let M := ((birthPositions D j).filter (fun i=>a≤ i.val ∧ i.val < e)).card+
      ((birthPositions V j).filter (fun i=>a≤ i.val ∧ i.val < e)).card
  let y := runNumerator D V a e g j t
  let H := markImbalance D V j e
  have hy : y≤S.card := by dsimp only [y,S,runNumerator]; omega
  have h' (i : Fin n) (hi : i∈S) : H-M≤markImbalance D V j (i.val+1) := by
    have hi' := (Finset.mem_filter.mp hi).2
    have hh := paidWord_markImbalance_lipschitz h j (i.val+1) e hj (by omega)
    have hD' : ((birthPositions D j).filter (fun k=>i.val+1≤ k.val ∧ k.val < e)).card≤
        ((birthPositions D j).filter (fun k=>a≤ k.val ∧ k.val < e)).card := by
      apply Finset.card_le_card
      intro k hk
      simp only [Finset.mem_filter] at hk ⊢
      exact ⟨hk.1,by omega,hk.2.2⟩
    have hV' : ((birthPositions V j).filter (fun k=>i.val+1≤ k.val ∧ k.val < e)).card≤
        ((birthPositions V j).filter (fun k=>a≤ k.val ∧ k.val < e)).card := by
      apply Finset.card_le_card
      intro k hk
      simp only [Finset.mem_filter] at hk ⊢
      exact ⟨hk.1,by omega,hk.2.2⟩
    have ht := hh.2
    change H≤markImbalance D V j (i.val+1)+(((birthPositions D j).filter (fun k=>i.val+1≤ k.val ∧ k.val < e)).card+((birthPositions V j).filter (fun k=>i.val+1≤ k.val ∧ k.val < e)).card) at ht
    change H-M≤markImbalance D V j (i.val+1)
    dsimp only [M]
    omega
  have hsum := Finset.sum_le_sum (s:=S) h'
  rw [Finset.sum_const,smul_eq_mul] at hsum
  have hm := Nat.mul_le_mul_right (H-M) hy
  change y≤L at hL
  have hmy := Nat.mul_le_mul_right M hL
  have htop : y*H≤y*(H-M)+y*M := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left y (by omega)
  exact htop.trans (Nat.add_le_add (hm.trans hsum) hmy)

end
end RKResearch.Certified.Graded.Chronological
