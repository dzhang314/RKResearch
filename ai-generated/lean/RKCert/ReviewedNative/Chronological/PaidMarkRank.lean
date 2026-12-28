module
public import RKCert.ReviewedNative.Chronological.BlockAssembly
import Mathlib.Data.Fintype.Sigma

@[expose] public section
namespace RKResearch.Certified.Graded.Chronological
open Module
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {n : ℕ}

/-- A mark retains its grade, kind, and physical site, even if several
of these marks have the same normalized active rank. -/
abbrev MarkAtom (D V : ℕ→Submodule K (Fin n→K)) (g q : ℕ) :=
  Σ j : Fin q,Sum ↥(birthPositions D (g+j.val)) ↥(birthPositions V (g+j.val))

def markAtomSite {D V : ℕ→Submodule K (Fin n→K)} {g q : ℕ}
    (i : MarkAtom D V g q) : Fin n :=
  match i.2 with
  | .inl k => k.val
  | .inr k => k.val

def markAtomIsD {D V : ℕ→Submodule K (Fin n→K)} {g q : ℕ}
    (i : MarkAtom D V g q) : Bool :=
  match i.2 with
  | .inl _ => true
  | .inr _ => false

theorem markAtom_card (D V : ℕ→Submodule K (Fin n→K)) (hD : Monotone D) (hV : Monotone V)
    (g q : ℕ) : Fintype.card (MarkAtom D V g q)=windowMarks D V g (g+q) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_sum,Fintype.card_coe]
  rw [Fin.sum_univ_eq_sum_range (fun u=>(birthPositions D (g+u)).card+(birthPositions V (g+u)).card) q]
  exact windowMarks_card_sum D V hD hV g q

def markEnum (D V : ℕ→Submodule K (Fin n→K)) (g q : ℕ) :
    Fin (Fintype.card (MarkAtom D V g q))≃MarkAtom D V g q :=
  (Fintype.equivFin (MarkAtom D V g q)).symm

def markStep (D V : ℕ→Submodule K (Fin n→K)) (g q : ℕ)
    (i : Fin (Fintype.card (MarkAtom D V g q))) : Fin q :=
  (markEnum D V g q i).1

def markIsD (D V : ℕ→Submodule K (Fin n→K)) (g q : ℕ)
    (i : Fin (Fintype.card (MarkAtom D V g q))) : Bool :=
  markAtomIsD (markEnum D V g q i)

def markSite (D V : ℕ→Submodule K (Fin n→K)) (g q : ℕ)
    (i : Fin (Fintype.card (MarkAtom D V g q))) : Fin n :=
  markAtomSite (markEnum D V g q i)

/-- Exact common-mesh integer encoding of the normalized rank.
The scale L at each grade is N/m_j, with N a common multiple. -/
def markMeshRank (D V : ℕ→Submodule K (Fin n→K)) (g q : ℕ) (L : Fin q→ℕ)
    (i : Fin (Fintype.card (MarkAtom D V g q))) : ℕ :=
  let j := markStep D V g q i
  prefixActive (activePositions (D (g+j.val)) (V (g+j.val))) ((markSite D V g q i).val+1)*L j

theorem prefixActive_at_site (S : Finset (Fin n)) (i : Fin n) (hi : i∈S) :
    prefixActive S (i.val+1)=prefixActive S i.val+1 := by
  have hh := filter_prefix_increment_card S i.val (i.val+1) (by omega)
  have he : (S.filter (fun k=>i.val≤ k.val ∧ k.val < i.val+1))={i} := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_singleton]
    constructor
    · rintro ⟨_,hl,hr⟩
      exact Fin.ext (by omega)
    · rintro rfl
      exact ⟨hi,le_rfl,by omega⟩
  rw [he,Finset.card_singleton] at hh
  exact hh.symm

theorem active_rank_sorted (S : Finset (Fin n)) (i : Fin S.card) :
    prefixActive S ((S.orderIsoOfFin rfl i).val.val+1)=i.val+1 := by
  rw [prefixActive_at_site S _ (S.orderIsoOfFin rfl i).property,prefixActive_sorted]

/-- The sorted active sites realize every right-endpoint rank once. -/
theorem sum_active_rank {M : Type*} [AddCommMonoid M] (S : Finset (Fin n)) (f : ℕ→M) :
    (∑ i∈S,f (prefixActive S (i.val+1)))=∑ k : Fin S.card,f (k.val+1) := by
  rw [← Finset.sum_coe_sort]
  let e := S.orderIsoOfFin rfl
  exact (Fintype.sum_equiv e.toEquiv (fun k=>f (k.val+1))
    (fun i : S=>f (prefixActive S (i.val.val+1))) (fun k=>by
      change f (k.val+1)=f (prefixActive S ((S.orderIsoOfFin rfl k).val.val+1))
      rw [active_rank_sorted])).symm

/-- Marks at or before an active site have no larger normalized
rank; marks strictly after it have no smaller normalized rank. -/
theorem mark_prefix_mesh_le (D V : ℕ→Submodule K (Fin n→K)) (g q : ℕ) (L : Fin q→ℕ)
    (i : Fin n) (k : Fin (Fintype.card (MarkAtom D V g q)))
    (h : (markSite D V g q k).val≤ i.val) :
    markMeshRank D V g q L k≤prefixActive
      (activePositions (D (g+(markStep D V g q k).val)) (V (g+(markStep D V g q k).val))) (i.val+1)*
        L (markStep D V g q k) :=
  Nat.mul_le_mul_right _ (prefixActive_mono _ (Nat.add_le_add_right h 1))

theorem mark_suffix_mesh_le (D V : ℕ→Submodule K (Fin n→K)) (g q : ℕ) (L : Fin q→ℕ)
    (i : Fin n) (k : Fin (Fintype.card (MarkAtom D V g q)))
    (h : i.val≤(markSite D V g q k).val) :
    prefixActive (activePositions (D (g+(markStep D V g q k).val)) (V (g+(markStep D V g q k).val))) (i.val+1)*
        L (markStep D V g q k)≤markMeshRank D V g q L k :=
  Nat.mul_le_mul_right _ (prefixActive_mono _ (Nat.add_le_add_right h 1))


/-- The physical D-prefix mark count is bounded by the same-grade
left histogram at the exact active rank. Ties are retained. -/
theorem markPrefix_histogram_bound (D V : ℕ→Submodule K (Fin n→K))
    (g q : ℕ) (L : Fin q→ℕ) (j : Fin q) (i : Fin n) :
    ((birthPositions D (g+j.val)).filter (fun k=>k.val < i.val+1)).card≤
      stepBroadLeft (markMeshRank D V g q L) (markStep D V g q) (markIsD D V g q) j 0
        (prefixActive (activePositions (D (g+j.val)) (V (g+j.val))) (i.val+1)*L j) := by
  let S := (birthPositions D (g+j.val)).filter (fun k=>k.val < i.val+1)
  let U := (broadLeftMarks (markMeshRank D V g q L) 0
    (prefixActive (activePositions (D (g+j.val)) (V (g+j.val))) (i.val+1)*L j)).filter
      (fun k=>markStep D V g q k=j ∧ markIsD D V g q k=true)
  let E := markEnum D V g q
  let f (k : S) : Fin (Fintype.card (MarkAtom D V g q)) := E.symm ⟨j,Sum.inl ⟨k.val,(Finset.mem_filter.mp k.property).1⟩⟩
  have hf (k : S) : f k∈U := by
    have hk := (Finset.mem_filter.mp k.property).2
    have hsite : markSite D V g q (f k)=k.val := by
      change markAtomSite (E (E.symm _))=_
      rw [E.apply_symm_apply]; rfl
    have hstep : markStep D V g q (f k)=j := by
      change (E (E.symm _)).1=_
      rw [E.apply_symm_apply]
    have hkind : markIsD D V g q (f k)=true := by
      change markAtomIsD (E (E.symm _))=_
      rw [E.apply_symm_apply]; rfl
    have hh := mark_prefix_mesh_le D V g q L i (f k) (by rw [hsite]; omega)
    rw [hstep] at hh
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [add_zero] using hh⟩,hstep,hkind⟩
  let F : S→U := fun k=>⟨f k,hf k⟩
  have hin : Function.Injective F := by
    intro k l hkl
    have heq : f k=f l := congrArg Subtype.val hkl
    have hh := congrArg markAtomSite (E.symm.injective heq)
    apply Subtype.ext
    exact hh
  change S.card≤U.card
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective F hin

/-- The physical V-suffix mark count is bounded by the same-grade
right histogram at the exact active rank. Ties are retained. -/
theorem markSuffix_histogram_bound (D V : ℕ→Submodule K (Fin n→K))
    (g q : ℕ) (L : Fin q→ℕ) (j : Fin q) (i : Fin n) :
    ((birthPositions V (g+j.val)).filter (fun k=>i.val+1≤ k.val)).card≤
      stepBroadRight (markMeshRank D V g q L) (markStep D V g q) (markIsD D V g q) j 0
        (prefixActive (activePositions (D (g+j.val)) (V (g+j.val))) (i.val+1)*L j) := by
  let S := (birthPositions V (g+j.val)).filter (fun k=>i.val+1≤ k.val)
  let U := (broadRightMarks (markMeshRank D V g q L) 0
    (prefixActive (activePositions (D (g+j.val)) (V (g+j.val))) (i.val+1)*L j)).filter
      (fun k=>markStep D V g q k=j ∧ markIsD D V g q k=false)
  let E := markEnum D V g q
  let f (k : S) : Fin (Fintype.card (MarkAtom D V g q)) := E.symm ⟨j,Sum.inr ⟨k.val,(Finset.mem_filter.mp k.property).1⟩⟩
  have hf (k : S) : f k∈U := by
    have hk := (Finset.mem_filter.mp k.property).2
    have hsite : markSite D V g q (f k)=k.val := by
      change markAtomSite (E (E.symm _))=_
      rw [E.apply_symm_apply]; rfl
    have hstep : markStep D V g q (f k)=j := by
      change (E (E.symm _)).1=_
      rw [E.apply_symm_apply]
    have hkind : markIsD D V g q (f k)=false := by
      change markAtomIsD (E (E.symm _))=_
      rw [E.apply_symm_apply]; rfl
    have hh := mark_suffix_mesh_le D V g q L i (f k) (by rw [hsite]; omega)
    rw [hstep] at hh
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [add_zero] using hh⟩,hstep,hkind⟩
  let F : S→U := fun k=>⟨f k,hf k⟩
  have hin : Function.Injective F := by
    intro k l hkl
    have heq : f k=f l := congrArg Subtype.val hkl
    have hh := congrArg markAtomSite (E.symm.injective heq)
    apply Subtype.ext
    exact hh
  change S.card≤U.card
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective F hin

theorem paidWord_active_histogram_bound {p : ℕ} {A : Matrix (Fin n) (Fin n) K} {b : Fin n→K}
    (h : RKResearch.Certified.Graded.HasACWordOrder p A b) (g q : ℕ) (j : Fin q) (hj : g+j.val+1<p)
    (L : Fin q→ℕ) (i : Fin n) :
    let D := paidWordDefect A b p
    let V := acWordSpace A
    let r := markMeshRank D V g q L
    let step := markStep D V g q
    let isD := markIsD D V g q
    let x := prefixActive (activePositions (D (g+j.val)) (V (g+j.val))) (i.val+1)*L j
    markImbalance D V (g+j.val) (i.val+1)≤1+min (stepBroadLeft r step isD j 0 x) (stepBroadRight r step isD j 0 x) := by
  have hh := paidWord_markImbalance_bounds h (g+j.val) (i.val+1) hj
  exact hh.trans (Nat.add_le_add_left (min_le_min (markPrefix_histogram_bound _ _ g q L j i)
    (markSuffix_histogram_bound _ _ g q L j i)) 1)


/-- The difficult global U contribution on the actual tableau,
with a common exact mesh and no continuous integral. The one-unit
part of each imbalance is separated before the histogram estimate. -/
theorem paidWord_mark_smoothing {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {p : ℕ} {A : Matrix (Fin n) (Fin n) K} {b : Fin n→K}
    (h : RKResearch.Certified.Graded.HasACWordOrder p A b) (g q : ℕ)
    (hp : g+q<p) (L : Fin q→ℕ) (N Lmax R : ℕ)
    (hN : ∀ j,(activePositions (paidWordDefect A b p (g+j.val)) (acWordSpace A (g+j.val))).card*L j=N)
    (hL : ∀ j,L j≤Lmax) (hn : 0 < N) (η S : F) (hη : 0<η) (hS : 0<S) :
    let D := paidWordDefect A b p
    let V := acWordSpace A
    let r := markMeshRank D V g q L
    let d := fun j : Fin q=>(activePositions (D (g+j.val)) (V (g+j.val))).card
    let x := fun j : Fin q=>fun i : Fin n=>prefixActive (activePositions (D (g+j.val)) (V (g+j.val))) (i.val+1)*L j
    (∑ j : Fin q,(∑ i∈activePositions (D (g+j.val)) (V (g+j.val)),
      ((markImbalance D V (g+j.val) (i.val+1)-1:ℕ):F)/
      (η*S+((min (outerLeftMarks r R (x j i)).card (outerRightMarks r R (x j i)).card:ℕ):F)))/(d j:F))≤
      1+((2*(R+Lmax)+1:ℕ):F)*(Fintype.card (MarkAtom D V g q):F)/(η*S*(N:F)) := by
  let D := paidWordDefect A b p
  let V := acWordSpace A
  let r := markMeshRank D V g q L
  let step := markStep D V g q
  let isD := markIsD D V g q
  let d := fun j : Fin q=>(activePositions (D (g+j.val)) (V (g+j.val))).card
  let H (x : ℕ) : F := η*S+((min (outerLeftMarks r R x).card (outerRightMarks r R x).card:ℕ):F)
  let f (j : Fin q) (k : ℕ) : F :=
    ((min (stepBroadLeft r step isD j 0 (k*L j)) (stepBroadRight r step isD j 0 (k*L j)):ℕ):F)/H (k*L j)
  have hden (x : ℕ) : 0 < H x := add_pos_of_pos_of_nonneg (mul_pos hη hS) (Nat.cast_nonneg _)
  have hs := smoothing_common_mesh_average r step isD d L N Lmax R hN hL hn η S hη hS
  change (∑ j : Fin q,(∑ i∈activePositions (D (g+j.val)) (V (g+j.val)),
      ((markImbalance D V (g+j.val) (i.val+1)-1:ℕ):F)/
        H (prefixActive (activePositions (D (g+j.val)) (V (g+j.val))) (i.val+1)*L j))/(d j:F))≤_
  refine (Finset.sum_le_sum (g:=fun j : Fin q=>(∑ k : Fin (d j),f j (k.val+1))/(d j:F)) (fun j _=>?_)).trans hs
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← sum_active_rank (activePositions (D (g+j.val)) (V (g+j.val))) (f j)]
  apply Finset.sum_le_sum
  intro i hi
  let x := prefixActive (activePositions (D (g+j.val)) (V (g+j.val))) (i.val+1)*L j
  change _/H x≤((min (stepBroadLeft r step isD j 0 x) (stepBroadRight r step isD j 0 x):ℕ):F)/H x
  apply div_le_div_of_nonneg_right _ (hden x).le
  have hh := paidWord_active_histogram_bound h g q j (by have := j.isLt; omega) L i
  change markImbalance D V (g+j.val) (i.val+1)≤1+min (stepBroadLeft r step isD j 0 x) (stepBroadRight r step isD j 0 x) at hh
  exact_mod_cast (show markImbalance D V (g+j.val) (i.val+1)-1≤min (stepBroadLeft r step isD j 0 x) (stepBroadRight r step isD j 0 x) from by omega)


/-- Restricting an increasing flag to a physical interval cannot
increase its rank increment. -/
theorem section_increment_le {U V : Submodule K (Fin n→K)} (h : U≤V) (a b : ℕ) :
    finrank K (sectionSpace V a b)-finrank K (sectionSpace U a b)≤finrank K V-finrank K U := by
  have he := image_rank_restrict (intervalRead (K:=K) (n:=n) a b) (U⊓naturalSuffix a) (V⊓naturalSuffix a)
    (inf_le_inf_right _ h)
  have hf := inf_rank_increment U V (naturalSuffix a) h
  have hg := Submodule.finrank_mono h
  change finrank K (sectionSpace V a b)+finrank K (U⊓naturalSuffix a : Submodule K (Fin n→K))≤
    finrank K (sectionSpace U a b)+finrank K (V⊓naturalSuffix a : Submodule K (Fin n→K)) at he
  omega

theorem sectionMarkCount_le_windowMarks (D V : ℕ→Submodule K (Fin n→K)) (hD : Monotone D) (hV : Monotone V)
    (a b g t : ℕ) (hgt : g≤t) :
    sectionMarkCount D V a b g t≤windowMarks D V g t := by
  unfold sectionMarkCount windowMarks
  exact Nat.add_le_add (section_increment_le (hD hgt) a b) (section_increment_le (hV hgt) a b)

theorem prefixActive_variation (D V : ℕ→Submodule K (Fin n→K)) (hD : Monotone D) (hV : Monotone V)
    (hDV : ∀ i,D i≤V i) (g j t a : ℕ) (hgj : g≤j) (hjt : j≤t) :
    prefixActive (activePositions (D j) (V j)) a≤prefixActive (activePositions (D g) (V g)) a+windowMarks D V g t ∧
    prefixActive (activePositions (D g) (V g)) a≤prefixActive (activePositions (D j) (V j)) a+windowMarks D V g t := by
  have hh := active_interval_variation D V hD hV hDV 0 a g j t (Nat.zero_le _) hgj hjt
  have hm := sectionMarkCount_le_windowMarks D V hD hV 0 a g t (hgj.trans hjt)
  dsimp only at hh
  simp only [zero_le,true_and] at hh
  change prefixActive (activePositions (D g) (V g)) a≤prefixActive (activePositions (D j) (V j)) a+
      sectionMarkCount D V 0 a g t ∧
    prefixActive (activePositions (D j) (V j)) a≤prefixActive (activePositions (D g) (V g)) a+
      sectionMarkCount D V 0 a g t at hh
  omega

/-- Every prefix count in the whole block/grade group differs from
its left-end initial value by at most the block active width plus
the group mark count. -/
theorem block_prefix_rank_variation (D V : ℕ→Submodule K (Fin n→K)) (hD : Monotone D) (hV : Monotone V)
    (hDV : ∀ i,D i≤V i) (g j t a b x : ℕ) (hgj : g≤j) (hjt : j≤t) (hax : a≤x) (hxb : x≤b) :
    let M := ((activePositions (D g) (V g)).filter (fun i=>a≤ i.val ∧ i.val < b)).card
    let m := windowMarks D V g t
    prefixActive (activePositions (D j) (V j)) x≤prefixActive (activePositions (D g) (V g)) a+M+m ∧
    prefixActive (activePositions (D g) (V g)) a≤prefixActive (activePositions (D j) (V j)) x+m := by
  have hh := prefixActive_variation D V hD hV hDV g j t x hgj hjt
  have hs := filter_prefix_increment_card (activePositions (D g) (V g)) a b (hax.trans hxb)
  have ha := prefixActive_mono (activePositions (D g) (V g)) hax
  have hb := prefixActive_mono (activePositions (D g) (V g)) hxb
  change prefixActive (activePositions (D g) (V g)) a+_=
    prefixActive (activePositions (D g) (V g)) b at hs
  dsimp only
  omega

/-- If a set of samples is within radius R of a mark, every one of
their separated-side weights is bounded by that mark's strict-rank
tent weight. This is the exact local premise for the global P bound. -/
theorem mesh_rank_tent_local {m : ℕ} (r : Fin m→ℕ) (R x : ℕ) (i : Fin m)
    (hx : x≤r i+R) (hi : r i≤x+R) :
    min (outerLeftMarks r R x).card (outerRightMarks r R x).card≤
      min (strictRankBelow r i) (strictRankAbove r i) := by
  apply min_le_min
  · apply Finset.card_le_card
    intro k hk
    simp only [outerLeftMarks,strictRankBelow,Finset.mem_filter,Finset.mem_univ,true_and] at hk ⊢
    omega
  · apply Finset.card_le_card
    intro k hk
    simp only [outerRightMarks,strictRankAbove,Finset.mem_filter,Finset.mem_univ,true_and] at hk ⊢
    omega


/-- A change in numerator and denominator is paid at the smaller
scale, with no dependence on the number of stages. -/
theorem normalized_rank_distance {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (m m' k k' D E : F) (hm : 0 < m) (hm' : 0 < m') (hk : 0≤ k) (hkm : k≤m)
    (hD : |k'-k|≤D) (hE : |m'-m|≤E) :
    |k'/m'-k/m|≤(D+E)/m' := by
  have hz0 : 0≤ k/m := div_nonneg hk hm.le
  have hz1 : k/m≤1 := (div_le_iff₀ hm).mpr (by rwa [one_mul])
  have he : k'/m'-k/m=(k'-k+(k/m)*(m-m'))/m' := by
    apply (eq_div_iff hm'.ne').mpr
    rw [sub_mul,div_mul_cancel₀ _ hm'.ne',mul_sub,div_mul_cancel₀ _ hm.ne']
    ring
  have hb : |k'-k+(k/m)*(m-m')|≤D+E := by
    refine (abs_add_le _ _).trans (add_le_add hD ?_)
    rw [abs_mul,abs_of_nonneg hz0,abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left hE hz0).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hz1 ((abs_nonneg _).trans hE))
  rw [he,abs_le]
  have hba := abs_le.mp hb
  constructor
  · apply (le_div_iff₀ hm').mpr
    rw [neg_mul,div_mul_cancel₀ _ hm'.ne']
    exact hba.1
  · apply (div_le_iff₀ hm').mpr
    rw [div_mul_cancel₀ _ hm'.ne']
    exact hba.2

end
end RKResearch.Certified.Graded.Chronological
