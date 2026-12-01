module
public import ERKCleanReceiverRawPrefixFloor
public import ERKTrackedProfileCompression
public import ERKOrderSixSevenTerminalAxis

@[expose] public section
namespace RKResearch.Certified.Graded

open RKResearch FiniteRootedTree Reverse Module
open scoped Matrix FiniteRootedTree
noncomputable section

variable {K : Type*} [Field K] {s : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K}

private abbrev originalBefore (i : Fin (s+1)) (j : Fin i.val) : Fin (s+1) :=
  Fin.castLE i.isLt.le j

private structure SevenRawRepresentatives (b : Fin (s+1)→K) (i : Fin (s+1)) where
  select : Fin 7→Fin i.val
  tag : Fin i.val→Fin 7
  mono : Monotone select
  earlier : ∀ j,select (tag j)≤j
  rawFixed : ∀ j,b (originalBefore i j)=0 → select (tag j)=j
  liveOrigin : ∀ j,b (originalBefore i j)≠0 → originalBefore i (select (tag j))=0
  lastNonorigin : originalBefore i (select (Fin.last 6))≠0
  lastRaw : b (originalBefore i (select (Fin.last 6)))=0
  lastIsLatest : ∀ j < i,b j=0 → j≤originalBefore i (select (Fin.last 6))
  lastFibre : ∀ j,tag j=Fin.last 6 ↔ j=select (Fin.last 6)

private theorem seven_raw_representatives (i : Fin (s+1))
    (positive : (0:Fin (s+1)) < i) (six : (originalInternalRawBefore b i).card=6) :
    Nonempty (SevenRawRepresentatives b i) := by
  classical
  let T := originalInternalRawBefore b i
  let S := insert 0 T
  have no : 0∉T := by simp [T,originalInternalRawBefore]
  have sT : T.card=6 := six
  have card : S.card=7 := by simp only [S,Finset.card_insert_of_notMem no,sT]
  let R := S.orderEmbOfFin card
  have rMem (k : Fin 7) : R k∈S := S.orderEmbOfFin_mem card k
  have allPrior (k : Fin 7) : R k < i := by
    rcases Finset.mem_insert.mp (rMem k) with h|h
    · rw [h]; exact positive
    · exact (Finset.mem_filter.mp h).2.2.1
  let e (k : Fin 7) : Fin i.val := ⟨(R k).val,allPrior k⟩
  let target (j : Fin i.val) : Fin (s+1) :=
    if b (originalBefore i j)=0 then originalBefore i j else 0
  have present (j : Fin i.val) : target j∈S := by
    by_cases raw : b (originalBefore i j)=0
    · rw [show target j=originalBefore i j by simp only [target,ite_eq_left raw]]
      by_cases root : originalBefore i j=0
      · rw [root]
        exact Finset.mem_insert_self ..
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,root,j.isLt,raw⟩))
    · rw [show target j=0 by simp only [target,ite_eq_right raw]]
      exact Finset.mem_insert_self ..
  have allRep (j : Fin i.val) : ∃ k : Fin 7,R k=target j := by
    have m : target j∈Set.range R := by
      rw [show Set.range R=(S:Set (Fin (s+1))) from Finset.range_orderEmbOfFin S card]
      exact present j
    exact m
  choose f info using allRep
  let last := Fin.last 6
  have topPositive : (0:Fin (s+1)) < R last :=
    (Fin.zero_le (R 0)).trans_lt (R.strictMono (by decide : (0:Fin 7) < Fin.last 6))
  have topNZ : R last≠0 := ne_of_gt topPositive
  have topRaw : b (R last)=0 := by
    have h := (Finset.mem_insert.mp (rMem last)).resolve_left topNZ
    exact (Finset.mem_filter.mp h).2.2.2
  have stay (j : Fin i.val) (raw : b (originalBefore i j)=0) : e (f j)=j := by
    have hit : R (f j)=originalBefore i j := by
      simpa only [target,ite_eq_left raw] using info j
    exact Fin.ext (congrArg (fun k : Fin (s+1)=>k.val) hit)
  have toOrig (j : Fin i.val) (live : b (originalBefore i j)≠0) : R (f j)=0 := by
    simpa only [target,ite_eq_right live] using info j
  refine ⟨⟨e,f,fun j k h=>R.monotone h,?_,stay,toOrig,topNZ,topRaw,?_,?_⟩⟩
  · intro j
    by_cases raw : b (originalBefore i j)=0
    · rw [stay j raw]
    · change (R (f j)).val≤j.val
      rw [toOrig j raw]
      exact Nat.zero_le _
  · intro j before raw
    have mem : j∈S := by
      by_cases atZero : j=0
      · exact Finset.mem_insert.mpr (Or.inl atZero)
      · exact Finset.mem_insert.mpr
          (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,atZero,before,raw⟩))
    have h : j∈Set.range R := by
      rw [show Set.range R=(S:Set (Fin (s+1))) from Finset.range_orderEmbOfFin S card]
      exact mem
    obtain ⟨k,jk⟩ := h
    change j≤R last
    rw [←jk]
    exact R.monotone (Fin.le_last k)
  · intro j
    constructor
    · intro hj
      by_cases raw : b (originalBefore i j)=0
      · have kept := stay j raw
        rw [hj] at kept
        exact kept.symm
      · have vanished := toOrig j raw
        rw [hj] at vanished
        exact (topNZ vanished).elim
    · intro hj
      rw [hj]
      apply R.injective
      have rawHere : b (originalBefore i (e last))=0 := topRaw
      have chosen : target (e last)=R last := by
        unfold target
        rw [ite_eq_left rawHere]
        rfl
      exact (info (e last)).trans chosen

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
    (a : K) (e : Fin 7→Fin i.val) (f : Fin i.val→Fin 7)
    (profiles : ∀ (k : Fin i.val) (t : FiniteRootedTree),(t.order:ℕ)≤6 →
      Φ t (a • prefixMatrix A i.isLt.le) (e (f k))=Φ t (a • prefixMatrix A i.isLt.le) k)
    (v : Fin 7→K)
    (hv : v∈treeSpace (trackedProfileMatrix (a • prefixMatrix A i.isLt.le) e f) 3) :
    ∃ u∈treeSpace A 3,∀ k : Fin i.val,u (originalBefore i k)=v (f k) := by
  let B := trackedProfileMatrix (a • prefixMatrix A i.isLt.le) e f
  let η : (Fin 7→K) →ₗ[K] (Fin i.val→K) := LinearMap.funLeft K K f
  let restriction := prefixRestrict (R:=K) i.isLt.le
  have inc : treeSpace B 3≤((treeSpace A 3).map restriction).comap η := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,ht,rfl⟩
    change η (Φ t B)∈(treeSpace A 3).map restriction
    refine ⟨a^((t.order:ℕ)-1) • Φ t A, (treeSpace A 3).smul_mem _ (Φ_mem_treeSpace A t ht),?_⟩
    ext k
    change (a^((t.order:ℕ)-1) • Φ t A) (originalBefore i k)=Φ t B (f k)
    rw [Φ_tracked_profileMatrix (a • prefixMatrix A i.isLt.le) e f profiles t (ht.trans (by decide : 4≤6))]
    rw [Function.comp_apply,profiles k t (ht.trans (by decide : 4≤6))]
    simp only [Φ_smul,Φ_prefix strict,Pi.smul_apply,prefixRestrict_apply] <;> rfl
  obtain ⟨u,hu,eq⟩ := inc hv
  exact ⟨u,hu,fun k=>congrFun eq k⟩

/-- At equality in the first donor count, the genuine low-degree
terminal coordinate of the normalized order-six prefix lifts to a
single-coordinate prefix of an original grade-three column. All
omitted living zero-clock stages also have the prescribed zero. -/
theorem clean_first_living_six_raw_localized_grade_three
    (strict : ∀ j k,j≤k → A j k=0)
    (clean : ∀ j,b j≠0 → ∀ v∈zeroSpace A 6,v j=0)
    {i : Fin (s+1)} (live : b i≠0) (clock : nodes A i≠0)
    (earliest : ∀ j < i,b j≠0 → nodes A j=0)
    (six : (originalInternalRawBefore b i).card=6) :
    ∃ r : Fin (s+1),r≠0 ∧ r < i ∧ b r=0 ∧
      (∀ j < i,b j=0 → j≤r) ∧ nodes A r=nodes A i ∧ A i r≠0 ∧
      ∃ u∈treeSpace A 3,∀ j < i,u j=if j=r then 1 else 0 := by
  classical
  have node0 : nodes A 0=0 := by
    simp [nodes,Matrix.mulVec,dotProduct,fun j=>strict 0 j (Fin.zero_le j)]
  have notOrigin : i≠0 := by
    intro hi
    exact clock (by rw [hi,node0])
  have positive : (0:Fin (s+1)) < i := Fin.pos_iff_ne_zero.mpr notOrigin
  obtain ⟨C⟩ := seven_raw_representatives i positive six
  let h : i.val≤s+1 := i.isLt.le
  let a := (nodes A i)⁻¹
  let P := a • prefixMatrix A h
  let w (j : Fin i.val) := a*A i (originalBefore i j)
  have paid : HasOrder 6 P w := exact_receiver_prefix_order strict i 6 clock (clean i live)
  have sP (j k : Fin i.val) (jk : j≤k) : P j k=0 := by
    change a*(prefixMatrix A h) j k=0
    rw [prefix_strict_lower strict h j k jk,mul_zero]
  have same (j : Fin i.val) (t : FiniteRootedTree) (ht : (t.order:ℕ)≤6) :
      Φ t P (C.select (C.tag j))=Φ t P j := by
    by_cases raw : b (originalBefore i j)=0
    · rw [C.rawFixed j raw]
    · have prev : originalBefore i j < i := j.isLt
      have php := equality_under_zero_clock strict (earliest _ prev raw) (clean _ raw) t ht
      simp only [P,Φ_smul,Φ_prefix strict,Pi.smul_apply,smul_eq_mul,prefixRestrict_apply]
      change a^((t.order:ℕ)-1)*Φ t A (originalBefore i (C.select (C.tag j)))=_
      rw [C.liveOrigin j raw,php]
  let B := trackedProfileMatrix P C.select C.tag
  let bw := trackedProfileGather C.tag w
  have bStrict : ∀ j k,j≤k → B j k=0 := tracked_profile_matrix_strict sP C.mono C.earlier
  have bOrder : HasOrder 6 B bw := tracked_profile_hasOrder C.select C.tag paid same
  obtain ⟨weight,unit,axis⟩ := order_six_seven_stage_terminal_axis bStrict bOrder
  let last := Fin.last 6
  let r := originalBefore i (C.select last)
  have mass : bw last=a*A i r := tracked_profile_singleton_fibre
    C.tag w last (C.select last) C.lastFibre
  have source : A i r≠0 := by
    intro vanish
    apply weight
    change bw last=0
    rw [mass,vanish,mul_zero]
  have stageClock : nodes P (C.select last)=1 :=
    (tracked_profile_nodes P C.select C.tag last).symm.trans unit
  have nodesP : nodes P=a • prefixRestrict h (nodes A) := by
    change (a • prefixMatrix A h)*ᵥ(1:Fin i.val→K)=_
    rw [Matrix.smul_mulVec]
    have id := prefix_mulVec strict h (1:Fin (s+1)→K)
    change prefixMatrix A h *ᵥ (1:Fin i.val→K)=prefixRestrict h (nodes A) at id
    rw [id]
  have value : (nodes A i)⁻¹*nodes A r=1 := by
    rw [nodesP] at stageClock
    exact stageClock
  have matchClock : nodes A r=nodes A i := by
    calc
      _=nodes A i*((nodes A i)⁻¹*nodes A r) := by rw [←mul_assoc,mul_inv_cancel₀ clock,one_mul]
      _=_ := by rw [value,mul_one]
  obtain ⟨u,hu,read⟩ := original_prefix_grade_three_from_full_copy strict i a C.select C.tag same
    (coordinate (K:=K) last) axis
  refine ⟨r,C.lastNonorigin,(C.select last).isLt,C.lastRaw,C.lastIsLatest,matchClock,source,u,hu,?_⟩
  intro j before
  let k : Fin i.val := ⟨j.val,before⟩
  have eqOriginal : originalBefore i k=j := Fin.ext rfl
  have h := read k
  rw [eqOriginal] at h
  rw [h]
  by_cases hit : j=r
  · have eqK : k=C.select last := Fin.ext (congrArg (fun l : Fin (s+1)=>l.val) hit)
    have t : C.tag k=last := (C.lastFibre k).2 eqK
    simp [coordinate,t,hit]
  · have nt : C.tag k≠last := by
      intro c
      apply hit
      rw [←eqOriginal,(C.lastFibre k).1 c]
    simp [coordinate,nt,hit]

#print axioms clean_first_living_six_raw_localized_grade_three

end
end RKResearch.Certified.Graded
end
