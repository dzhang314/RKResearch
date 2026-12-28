module
public import RKCert.ReviewedNative.Chronological.RunAssembly

@[expose] public section
namespace RKResearch.Certified.Graded.Chronological
open Module
open scoped Classical
noncomputable section
variable {n c : ℕ}

/-- Monotone cut positions, including the two physical endpoints.
Empty cells are harmless and may be retained. -/
structure PhysicalCuts (n c : ℕ) where
  cut : ℕ→ℕ
  mono : Monotone cut
  first : cut 0=0
  last : cut c=n

theorem PhysicalCuts.exists_cell (P : PhysicalCuts n c) (i : Fin n) :
    ∃ k, k < c ∧ i.val < P.cut (k+1) := by
  have hc : 0<c := by
    by_contra hn
    have : c=0 := by omega
    have h := P.last
    have h0 : P.cut c=P.cut 0 := congrArg P.cut this
    rw [P.first] at h0
    have : n=0 := h.symm.trans h0
    have := i.isLt
    omega
  refine ⟨c-1,by omega,?_⟩
  rw [show c-1+1=c by omega,P.last]
  exact i.isLt

def PhysicalCuts.cell (P : PhysicalCuts n c) (i : Fin n) : Fin c :=
  ⟨Nat.find (P.exists_cell i),(Nat.find_spec (P.exists_cell i)).1⟩

theorem PhysicalCuts.cell_upper (P : PhysicalCuts n c) (i : Fin n) :
    i.val < P.cut ((P.cell i).val+1) := (Nat.find_spec (P.exists_cell i)).2

theorem PhysicalCuts.cell_lower (P : PhysicalCuts n c) (i : Fin n) :
    P.cut (P.cell i).val≤ i.val := by
  let k := (P.cell i).val
  change P.cut k≤ i.val
  by_cases hk : k=0
  · rw [hk,P.first]; exact Nat.zero_le _
  · by_contra h
    have he : k-1 < Nat.find (P.exists_cell i) := by change k-1 < k; omega
    have hh := Nat.find_min (P.exists_cell i) he
    push Not at hh
    have ht := hh (by have := (P.cell i).isLt; omega)
    rw [show k-1+1=k by omega] at ht
    exact h ht

theorem PhysicalCuts.cell_interval_iff (P : PhysicalCuts n c) (k : Fin c) (i : Fin n) :
    P.cell i=k ↔ P.cut k.val≤ i.val ∧ i.val < P.cut (k.val+1) := by
  constructor
  · intro h
    rw [← h]
    exact ⟨P.cell_lower i,P.cell_upper i⟩
  · rintro ⟨hlo,hhi⟩
    apply Fin.ext
    have h1 : (P.cell i).val≤k.val := Nat.find_min' (P.exists_cell i) ⟨k.isLt,hhi⟩
    have h2 : k.val≤(P.cell i).val := by
      by_contra hn
      have he := P.mono (show (P.cell i).val+1≤k.val from by omega)
      have hu := P.cell_upper i
      omega
    omega

def PhysicalCuts.partition (P : PhysicalCuts n c) : CellPartition n c where
  cell := P.cell
  lo k := P.cut k.val
  hi k := P.cut (k.val+1)
  mono := by
    intro i j hij
    change (P.cell i).val≤(P.cell j).val
    exact Nat.find_min' (P.exists_cell i) ⟨(P.cell j).isLt,lt_of_le_of_lt hij (P.cell_upper j)⟩
  interval_iff := P.cell_interval_iff

theorem PhysicalCuts.partition_lo_le_hi (P : PhysicalCuts n c) (k : Fin c) :
    P.partition.lo k≤P.partition.hi k := P.mono (Nat.le_succ _)

theorem PhysicalCuts.partition_hi_le (P : PhysicalCuts n c) (k : Fin c) :
    P.partition.hi k≤n := by
  change P.cut (k.val+1)≤n
  exact (P.mono (show k.val+1≤c from by have := k.isLt; omega)).trans_eq P.last

def prefixActive (S : Finset (Fin n)) (a : ℕ) : ℕ :=
  (S.filter (fun i=>i.val < a)).card

theorem prefixActive_mono (S : Finset (Fin n)) : Monotone (prefixActive S) := by
  intro a b hab
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1,hi.2.trans_le hab⟩

theorem prefixActive_zero (S : Finset (Fin n)) : prefixActive S 0=0 := by
  simp [prefixActive]

theorem prefixActive_end (S : Finset (Fin n)) : prefixActive S n=S.card := by
  unfold prefixActive
  rw [Finset.filter_true_of_mem (fun i _=>i.isLt)]

theorem prefixActive_sorted (S : Finset (Fin n)) (i : Fin S.card) :
    prefixActive S ((S.orderIsoOfFin rfl i).val.val)=i.val := by
  let e := S.orderIsoOfFin rfl
  have he : (Finset.Iio i).map (S.orderEmbOfFin rfl).toEmbedding=
      S.filter (fun j=>j.val < (e i).val.val) := by
    ext j
    constructor
    · rintro hj
      obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hj
      have hk' := Finset.mem_Iio.mp hk
      have hm : e k < e i := e.strictMono hk'
      exact Finset.mem_filter.mpr ⟨(e k).property,hm⟩
    · intro hj
      obtain ⟨hjS,hjl⟩ := Finset.mem_filter.mp hj
      let k := e.symm ⟨j,hjS⟩
      have hk : k < i := by
        apply e.strictMono.lt_iff_lt.mp
        rw [e.apply_symm_apply]
        exact hjl
      exact Finset.mem_map.mpr ⟨k,Finset.mem_Iio.mpr hk,congrArg Subtype.val (e.apply_symm_apply ⟨j,hjS⟩)⟩
  change (S.filter (fun j=>j.val < (e i).val.val)).card=i.val
  rw [← he,Finset.card_map,Fin.card_Iio]

/-- First cut of a positive group is before the first excluded active
point; the zero cut and the terminal cut include unused physical sites. -/
def activePrefixCut (S : Finset (Fin n)) (q : ℕ) : ℕ :=
  if q=0 then 0 else if h : q<S.card then (S.orderIsoOfFin rfl ⟨q,h⟩).val.val else n

theorem activePrefixCut_zero (S : Finset (Fin n)) : activePrefixCut S 0=0 := by simp [activePrefixCut]

theorem activePrefixCut_le (S : Finset (Fin n)) (q : ℕ) : activePrefixCut S q≤n := by
  unfold activePrefixCut
  split
  · omega
  · split
    · exact (Fin.isLt _).le
    · omega

theorem activePrefixCut_count (S : Finset (Fin n)) (q : ℕ) :
    prefixActive S (activePrefixCut S q)=min q S.card := by
  unfold activePrefixCut
  split
  · rename_i h
    rw [prefixActive_zero,h,zero_min]
  · split
    · rename_i h
      rw [prefixActive_sorted,min_eq_left h.le]
    · rename_i h
      rw [prefixActive_end,min_eq_right (le_of_not_gt h)]

theorem activePrefixCut_mono (S : Finset (Fin n)) : Monotone (activePrefixCut S) := by
  intro q r hqr
  by_cases he : q=r
  · rw [he]
  · have hlt : q < r := lt_of_le_of_ne hqr he
    unfold activePrefixCut
    split
    · omega
    · rename_i hq
      have hr : r≠0 := by omega
      rw [if_neg hr]
      split
      · rename_i hqc
        split
        · rename_i hrc
          exact (S.orderIsoOfFin rfl).monotone (show (⟨q,hqc⟩ : Fin S.card)≤⟨r,hrc⟩ from hqr)
        · exact (Fin.isLt _).le
      · rename_i hqc
        rw [dif_neg (show ¬r<S.card from by omega)]

/-- A physical partition with at most M active positions in each cell.
Using floor(m/M)+1 permits a harmless empty last cell at exact multiples. -/
def activeCuts (S : Finset (Fin n)) (M : ℕ) (hM : 0<M) : PhysicalCuts n (S.card/M+1) where
  cut k := activePrefixCut S (k*M)
  mono := fun _ _ h=>activePrefixCut_mono S (Nat.mul_le_mul_right M h)
  first := by rw [zero_mul,activePrefixCut_zero]
  last := by
    have h : S.card < (S.card/M+1)*M := by
      rw [Nat.add_mul,one_mul]
      have he := Nat.div_add_mod S.card M
      have hm := Nat.mod_lt S.card hM
      rw [Nat.mul_comm M _] at he
      omega
    rw [activePrefixCut,if_neg (by omega),dif_neg (by omega)]

theorem activeCuts_cell_count (S : Finset (Fin n)) (M : ℕ) (hM : 0<M)
    (k : Fin (S.card/M+1)) :
    ((S.filter (fun i=>(activeCuts S M hM).partition.lo k≤ i.val ∧ i.val <
      (activeCuts S M hM).partition.hi k))).card≤M := by
  let P := activeCuts S M hM
  have h := filter_prefix_increment_card S (P.cut k.val) (P.cut (k.val+1)) (P.mono (Nat.le_succ _))
  change prefixActive S (P.cut k.val)+(S.filter (fun i=>P.cut k.val≤ i.val ∧ i.val < P.cut (k.val+1))).card=
    prefixActive S (P.cut (k.val+1)) at h
  change (S.filter (fun i=>P.cut k.val≤ i.val ∧ i.val < P.cut (k.val+1))).card≤M
  change prefixActive S (activePrefixCut S (k.val*M))+_=
    prefixActive S (activePrefixCut S ((k.val+1)*M)) at h
  rw [activePrefixCut_count,activePrefixCut_count,Nat.add_mul,one_mul] at h
  omega


/-- Restrict a cut partition to consecutive cell indices [r,s). -/
def PhysicalCuts.restrict (P : PhysicalCuts n c) (r s : ℕ) (hrs : r≤s) (hsc : s≤c) :
    PhysicalCuts (P.cut s-P.cut r) (s-r) where
  cut k := P.cut (min (r+k) s)-P.cut r
  mono := by
    intro i j hij
    exact Nat.sub_le_sub_right (P.mono (min_le_min (Nat.add_le_add_left hij r) le_rfl)) _
  first := by simp [min_eq_left hrs]
  last := by rw [show r+(s-r)=s by omega,min_self]

theorem PhysicalCuts.restrict_cut (P : PhysicalCuts n c) (r s : ℕ) (hrs : r≤s) (hsc : s≤c)
    (k : ℕ) (hk : k≤s-r) :
    P.cut r+(P.restrict r s hrs hsc).cut k=P.cut (r+k) := by
  have he : r+k≤s := by omega
  change P.cut r+(P.cut (min (r+k) s)-P.cut r)=P.cut (r+k)
  rw [min_eq_left he,Nat.add_sub_cancel' (P.mono (by omega))]

def PhysicalCuts.runCellIndex (P : PhysicalCuts n c) (r s : ℕ) (hsc : s≤c)
    (i : Fin (s-r)) : Fin c :=
  ⟨r+i.val,by have := i.isLt; omega⟩

theorem PhysicalCuts.sum_active_cells (P : PhysicalCuts n c) (S : Finset (Fin n)) :
    (∑ k : Fin c,(S.filter (fun i=>P.cut k.val≤ i.val ∧ i.val < P.cut (k.val+1))).card)=S.card := by
  simp only [← P.cell_interval_iff,Finset.card_filter]
  rw [Finset.sum_comm]
  have h (i : Fin n) : (∑ k : Fin c,if P.cell i=k then 1 else 0)=1 := by simp
  simp only [h,Finset.sum_const,smul_eq_mul,mul_one]

variable {K : Type*} [Field K] in
theorem active_interval_variation (D V : ℕ→Submodule K (Fin n→K)) (hD : Monotone D)
    (hV : Monotone V) (hDV : ∀ i,D i≤V i) (a b g j t : ℕ) (hab : a≤b) (hgj : g≤j) (hjt : j≤t) :
    let ng := ((activePositions (D g) (V g)).filter (fun i=>a≤ i.val ∧ i.val < b)).card
    let nj := ((activePositions (D j) (V j)).filter (fun i=>a≤ i.val ∧ i.val < b)).card
    let m := sectionMarkCount D V a b g t
    ng≤nj+m ∧ nj≤ng+m := by
  rw [activePositions_interval_card _ _ (hDV g) a b hab,activePositions_interval_card _ _ (hDV j) a b hab]
  have h1 := Submodule.finrank_mono (sectionSpace_mono (hD hgj) a b)
  have h2 := Submodule.finrank_mono (sectionSpace_mono (hD hjt) a b)
  have h3 := Submodule.finrank_mono (sectionSpace_mono (hV hgj) a b)
  have h4 := Submodule.finrank_mono (sectionSpace_mono (hV hjt) a b)
  have h5 := Submodule.finrank_mono (sectionSpace_mono (hDV g) a b)
  have h6 := Submodule.finrank_mono (sectionSpace_mono (hDV j) a b)
  dsimp only [sectionMarkCount]
  omega

end
end RKResearch.Certified.Graded.Chronological
