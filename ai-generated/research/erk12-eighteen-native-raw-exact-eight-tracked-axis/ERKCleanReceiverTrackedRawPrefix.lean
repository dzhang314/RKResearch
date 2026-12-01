module
public import ERKCleanReceiverRawPrefixFloor
public import ERKTrackedProfileCompression
public import ERKOrderSixTrackedTerminalRank

@[expose] public section
namespace RKResearch.Certified.Graded

open RKResearch FiniteRootedTree Reverse Module
open scoped Matrix FiniteRootedTree
noncomputable section

variable {K : Type*} [Field K] {s : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K}

abbrev trackedRawPrefixIndex (i : Fin (s+1)) (j : Fin i.val) : Fin (s+1) :=
  Fin.castLE i.isLt.le j

/-- The actual chronological representatives of the origin and every
nonorigin raw predecessor. A nonorigin representative has a singleton
fibre; living predecessors can be identified only with the origin. -/
structure TrackedRawPrefixRepresentatives (b : Fin (s+1)→K)
    (i : Fin (s+1)) (m : ℕ) where
  select : Fin (m+1)→Fin i.val
  tag : Fin i.val→Fin (m+1)
  mono : Monotone select
  earlier : ∀ j,select (tag j)≤j
  rawFixed : ∀ j,b (trackedRawPrefixIndex i j)=0 → select (tag j)=j
  liveOrigin : ∀ j,b (trackedRawPrefixIndex i j)≠0 → trackedRawPrefixIndex i (select (tag j))=0
  nonoriginRaw : ∀ t,trackedRawPrefixIndex i (select t)≠0 → b (trackedRawPrefixIndex i (select t))=0
  nonoriginFibre : ∀ t,trackedRawPrefixIndex i (select t)≠0 →
    ∀ j,tag j=t ↔ j=select t

theorem tracked_raw_prefix_representatives (i : Fin (s+1)) {m : ℕ}
    (positive : (0:Fin (s+1)) < i) (count : (originalInternalRawBefore b i).card=m) :
    Nonempty (TrackedRawPrefixRepresentatives b i m) := by
  classical
  let T := originalInternalRawBefore b i
  let S := insert 0 T
  have no : 0∉T := by simp [T,originalInternalRawBefore]
  have d : T.card=m := count
  have card : S.card=m+1 := by simp only [S,Finset.card_insert_of_notMem no,d]
  let R := S.orderEmbOfFin card
  have rMem (k : Fin (m+1)) : R k∈S := S.orderEmbOfFin_mem card k
  have allPrior (k : Fin (m+1)) : R k < i := by
    rcases Finset.mem_insert.mp (rMem k) with h|h
    · rw [h]; exact positive
    · exact (Finset.mem_filter.mp h).2.2.1
  let e (k : Fin (m+1)) : Fin i.val := ⟨(R k).val,allPrior k⟩
  let target (j : Fin i.val) : Fin (s+1) :=
    if b (trackedRawPrefixIndex i j)=0 then trackedRawPrefixIndex i j else 0
  have present (j : Fin i.val) : target j∈S := by
    by_cases raw : b (trackedRawPrefixIndex i j)=0
    · rw [show target j=trackedRawPrefixIndex i j by simp only [target,ite_eq_left raw]]
      by_cases root : trackedRawPrefixIndex i j=0
      · rw [root]
        exact Finset.mem_insert_self ..
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,root,j.isLt,raw⟩))
    · rw [show target j=0 by simp only [target,ite_eq_right raw]]
      exact Finset.mem_insert_self ..
  have allRep (j : Fin i.val) : ∃ k : Fin (m+1),R k=target j := by
    have h : target j∈Set.range R := by
      rw [show Set.range R=(S:Set (Fin (s+1))) from Finset.range_orderEmbOfFin S card]
      exact present j
    exact h
  choose f info using allRep
  have stay (j : Fin i.val) (raw : b (trackedRawPrefixIndex i j)=0) : e (f j)=j := by
    have hit : R (f j)=trackedRawPrefixIndex i j := by
      simpa only [target,ite_eq_left raw] using info j
    exact Fin.ext (congrArg (fun k : Fin (s+1)=>k.val) hit)
  have toOrig (j : Fin i.val) (live : b (trackedRawPrefixIndex i j)≠0) : R (f j)=0 := by
    simpa only [target,ite_eq_right live] using info j
  have rawRep (t : Fin (m+1)) (nz : R t≠0) : b (R t)=0 := by
    have h := (Finset.mem_insert.mp (rMem t)).resolve_left nz
    exact (Finset.mem_filter.mp h).2.2.2
  refine ⟨⟨e,f,fun j k h=>R.monotone h,?_,stay,toOrig,rawRep,?_⟩⟩
  · intro j
    by_cases raw : b (trackedRawPrefixIndex i j)=0
    · rw [stay j raw]
    · change (R (f j)).val≤j.val
      rw [toOrig j raw]
      exact Nat.zero_le _
  · intro t nz j
    constructor
    · intro hj
      by_cases raw : b (trackedRawPrefixIndex i j)=0
      · have kept := stay j raw
        rw [hj] at kept
        exact kept.symm
      · have vanished := toOrig j raw
        rw [hj] at vanished
        exact (nz vanished).elim
    · intro hj
      rw [hj]
      apply R.injective
      have rawHere : b (trackedRawPrefixIndex i (e t))=0 := rawRep t nz
      have chosen : target (e t)=R t := by
        unfold target
        rw [ite_eq_left rawHere]
        rfl
      exact (info (e t)).trans chosen

def trackedRawPrefixBase (A : Matrix (Fin (s+1)) (Fin (s+1)) K) (i : Fin (s+1)) :
    Matrix (Fin i.val) (Fin i.val) K :=
  (nodes A i)⁻¹ • prefixMatrix A i.isLt.le

def trackedRawOrderSixMatrix (A : Matrix (Fin (s+1)) (Fin (s+1)) K) (i : Fin (s+1))
    {m : ℕ} (R : TrackedRawPrefixRepresentatives b i m) : Matrix (Fin (m+1)) (Fin (m+1)) K :=
  trackedProfileMatrix (trackedRawPrefixBase A i) R.select R.tag

def trackedRawOrderSixWeight (A : Matrix (Fin (s+1)) (Fin (s+1)) K) (i : Fin (s+1))
    {m : ℕ} (R : TrackedRawPrefixRepresentatives b i m) : Fin (m+1)→K :=
  trackedProfileGather R.tag (fun j=>(nodes A i)⁻¹*A i (trackedRawPrefixIndex i j))

variable [CharZero K]

private theorem equality_under_zero_clock
    (strict : ∀ i j,i≤j → A i j=0) {j : Fin (s+1)}
    (clock : nodes A j=0) (clean : ∀ v∈zeroSpace A 6,v j=0)
    (t : FiniteRootedTree) (ht : (t.order:ℕ)≤6) :
    Φ t A 0=Φ t A j := by
  by_cases leaf : t=.leaf
  · subst t
    rfl
  let k := (t.order:ℕ)-1
  have one : 1≤(t.order:ℕ) := t.order.pos
  have rank : t.order=(clockTree k).order := by
    apply PNat.eq
    rw [order_clockTree]
    dsimp [k]
    omega
  have positive : k≠0 := by
    intro z
    apply leaf
    apply (coe_order_eq_one_iff_leaf t).mp
    dsimp [k] at z
    omega
  have paid := clean _ (normDiff_mem A t (clockTree k) rank (ht.trans (Nat.le_succ 6)))
  rw [Pi.sub_apply,normTree_clockTree] at paid
  change normTree A t j-(nodes A j)^k=0 at paid
  rw [clock,zero_pow positive,sub_zero] at paid
  change ((t.forestFactorial:ℕ):K)*Φ t A j=0 at paid
  rw [Φ_origin_nonleaf strict t leaf]
  exact ((mul_eq_zero.mp paid).resolve_left (Nat.cast_ne_zero.mpr t.forestFactorial.ne_zero)).symm

private theorem original_prefix_grade_three_from_full_copy
    (strict : ∀ j k,j≤k → A j k=0) (i : Fin (s+1))
    {m : ℕ} (a : K) (e : Fin (m+1)→Fin i.val) (f : Fin i.val→Fin (m+1))
    (profiles : ∀ (k : Fin i.val) (t : FiniteRootedTree),(t.order:ℕ)≤6 →
      Φ t (a • prefixMatrix A i.isLt.le) (e (f k))=Φ t (a • prefixMatrix A i.isLt.le) k)
    (v : Fin (m+1)→K)
    (hv : v∈treeSpace (trackedProfileMatrix (a • prefixMatrix A i.isLt.le) e f) 3) :
    ∃ u∈treeSpace A 3,∀ k : Fin i.val,u (trackedRawPrefixIndex i k)=v (f k) := by
  let B := trackedProfileMatrix (a • prefixMatrix A i.isLt.le) e f
  let η : (Fin (m+1)→K) →ₗ[K] (Fin i.val→K) := LinearMap.funLeft K K f
  let restriction := prefixRestrict (R:=K) i.isLt.le
  have inc : treeSpace B 3≤((treeSpace A 3).map restriction).comap η := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,ht,rfl⟩
    change η (Φ t B)∈(treeSpace A 3).map restriction
    refine ⟨a^((t.order:ℕ)-1) • Φ t A, (treeSpace A 3).smul_mem _ (Φ_mem_treeSpace A t ht),?_⟩
    ext k
    change (a^((t.order:ℕ)-1) • Φ t A) (trackedRawPrefixIndex i k)=Φ t B (f k)
    rw [Φ_tracked_profileMatrix (a • prefixMatrix A i.isLt.le) e f profiles t (ht.trans (by decide : 4≤6))]
    rw [Function.comp_apply,profiles k t (ht.trans (by decide : 4≤6))]
    simp only [Φ_smul,Φ_prefix strict,Pi.smul_apply,prefixRestrict_apply] <;> rfl
  obtain ⟨u,hu,eq⟩ := inc hv
  exact ⟨u,hu,fun k=>congrFun eq k⟩

private theorem tracked_raw_profile_paid
    (strict : ∀ j k,j≤k → A j k=0)
    (clean : ∀ j,b j≠0 → ∀ v∈zeroSpace A 6,v j=0)
    {i : Fin (s+1)} (earliest : ∀ j < i,b j≠0 → nodes A j=0)
    {m : ℕ} (R : TrackedRawPrefixRepresentatives b i m) :
    ∀ (j : Fin i.val) (t : FiniteRootedTree), (t.order:ℕ)≤6 →
      Φ t (trackedRawPrefixBase A i) (R.select (R.tag j))=Φ t (trackedRawPrefixBase A i) j := by
  intro j t ht
  by_cases raw : b (trackedRawPrefixIndex i j)=0
  · rw [R.rawFixed j raw]
  · have before : trackedRawPrefixIndex i j < i := j.isLt
    have p := equality_under_zero_clock strict (earliest _ before raw) (clean _ raw) t ht
    simp only [trackedRawPrefixBase,Φ_smul,Φ_prefix strict,Pi.smul_apply,smul_eq_mul,prefixRestrict_apply]
    change (nodes A i)⁻¹^((t.order:ℕ)-1)*Φ t A (trackedRawPrefixIndex i (R.select (R.tag j)))=_
    rw [R.liveOrigin j raw,p]

/-- The tracked normalized tableau is strict and has order six, with
its literal origin and all original raw predecessors retained. -/
theorem tracked_raw_order_six_prefix_paid
    (strict : ∀ j k,j≤k → A j k=0)
    (clean : ∀ j,b j≠0 → ∀ v∈zeroSpace A 6,v j=0)
    {i : Fin (s+1)} (li : b i≠0) (ci : nodes A i≠0)
    (earliest : ∀ j < i,b j≠0 → nodes A j=0)
    {m : ℕ} (R : TrackedRawPrefixRepresentatives b i m) :
    (∀ j k,j≤k → trackedRawOrderSixMatrix A i R j k=0) ∧
      HasOrder 6 (trackedRawOrderSixMatrix A i R) (trackedRawOrderSixWeight A i R) := by
  have paid := exact_receiver_prefix_order strict i 6 ci (clean i li)
  have sP (j k : Fin i.val) (jk : j≤k) : trackedRawPrefixBase A i j k=0 := by
    change (nodes A i)⁻¹*(prefixMatrix A i.isLt.le) j k=0
    rw [prefix_strict_lower strict i.isLt.le j k jk,mul_zero]
  exact ⟨tracked_profile_matrix_strict sP R.mono R.earlier,
    tracked_profile_hasOrder R.select R.tag paid (tracked_raw_profile_paid strict clean earliest R)⟩

/-- A supplied actual last-active axis of the normalized, tracked
order-six prefix lifts to the original same-clock cubic marker.
It need not be the physically last retained or last raw site. -/
theorem clean_tracked_last_active_cubic_axis_lifts
    (strict : ∀ j k,j≤k → A j k=0)
    (clean : ∀ j,b j≠0 → ∀ v∈zeroSpace A 6,v j=0)
    {i : Fin (s+1)} (li : b i≠0) (ci : nodes A i≠0)
    (earliest : ∀ j < i,b j≠0 → nodes A j=0)
    {m : ℕ} (R : TrackedRawPrefixRepresentatives b i m) {t : Fin (m+1)}
    (last : LastActive (trackedRawOrderSixWeight A i R) t)
    (axis : coordinate (K:=K) t∈treeSpace (trackedRawOrderSixMatrix A i R) 3) :
    ∃ r : Fin (s+1),r≠0 ∧ r < i ∧ b r=0 ∧ nodes A r=nodes A i ∧ A i r≠0 ∧
      ∃ g∈treeSpace A 3,∀ j < i,g j=if j=r then 1 else 0 := by
  classical
  let a := (nodes A i)⁻¹
  let r := trackedRawPrefixIndex i (R.select t)
  obtain ⟨st,ord⟩ := tracked_raw_order_six_prefix_paid strict clean li ci earliest R
  have u := order_six_last_active_cubic_axis_is_unit st ord last axis
  have stageClock : nodes (trackedRawPrefixBase A i) (R.select t)=1 :=
    (tracked_profile_nodes (trackedRawPrefixBase A i) R.select R.tag t).symm.trans u
  have nodesP : nodes (trackedRawPrefixBase A i)=a • prefixRestrict i.isLt.le (nodes A) := by
    change (a • prefixMatrix A i.isLt.le)*ᵥ(1:Fin i.val→K)=_
    rw [Matrix.smul_mulVec]
    have eq := prefix_mulVec strict i.isLt.le (1:Fin (s+1)→K)
    change prefixMatrix A i.isLt.le *ᵥ (1:Fin i.val→K)=prefixRestrict i.isLt.le (nodes A) at eq
    rw [eq]
  have value : a*nodes A r=1 := by
    rw [nodesP] at stageClock
    exact stageClock
  have matchClock : nodes A r=nodes A i := by
    calc
      _=nodes A i*(a*nodes A r) := by rw [←mul_assoc,mul_inv_cancel₀ ci,one_mul]
      _=_ := by rw [value,mul_one]
  have node0 : nodes A 0=0 := by
    simp [nodes,Matrix.mulVec,dotProduct,fun j=>strict 0 j (Fin.zero_le j)]
  have rn : r≠0 := by
    intro h
    apply ci
    rw [←matchClock,h,node0]
  have fibre := R.nonoriginFibre t rn
  have mass : trackedRawOrderSixWeight A i R t=a*A i r :=
    tracked_profile_singleton_fibre R.tag _ t (R.select t) fibre
  have tap : A i r≠0 := by
    intro vanish
    exact last.live (by rw [mass,vanish,mul_zero])
  obtain ⟨g,hg,read⟩ := original_prefix_grade_three_from_full_copy strict i a R.select R.tag
    (tracked_raw_profile_paid strict clean earliest R) (coordinate (K:=K) t) axis
  refine ⟨r,rn,(R.select t).isLt,R.nonoriginRaw t rn,matchClock,tap,g,hg,?_⟩
  intro j before
  let k : Fin i.val := ⟨j.val,before⟩
  have eqOriginal : trackedRawPrefixIndex i k=j := Fin.ext rfl
  have h := read k
  rw [eqOriginal] at h
  rw [h]
  by_cases hit : j=r
  · have eqK : k=R.select t := Fin.ext (congrArg (fun l : Fin (s+1)=>l.val) hit)
    have tag : R.tag k=t := (fibre k).2 eqK
    simp [coordinate,tag,hit]
  · have diff : R.tag k≠t := by
      intro z
      apply hit
      rw [←eqOriginal,(fibre k).1 z]
    simp [coordinate,diff,hit]

#print axioms tracked_raw_prefix_representatives
#print axioms tracked_raw_order_six_prefix_paid
#print axioms clean_tracked_last_active_cubic_axis_lifts

end
end RKResearch.Certified.Graded
end
