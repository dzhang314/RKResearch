module
public import RKCert.ReviewedNative.TreeSignatureStability
public import RKCert.ReviewedNative.HeightGridAssembly

@[expose] public section
namespace RKResearch.Certified.SignatureHeightModel
open RKResearch FiniteRootedTree FiniteSeries FiniteFieldPrefixCodes TreeSignatureStability NilpotentFeedback
open scoped Classical FiniteRootedTree Matrix
noncomputable section
variable (q : ℕ) (hq : 1 < q) (p : ℕ)

abbrev T := Grid.RealizedCode q hq (p+1)

def rep (a : T q hq p) : {t : FiniteRootedTree // t.order.val ≤ p+1} :=
  Classical.choose a.property

theorem rep_code (a : T q hq p) : Grid.classCode q hq (p+1) (rep q hq p a) = a :=
  Subtype.ext (Classical.choose_spec a.property)

def classOf (t : FiniteRootedTree) : T q hq p :=
  if ht : t.order.val ≤ p+1 then Grid.classCode q hq (p+1) ⟨t,ht⟩
  else Grid.classCode q hq (p+1) ⟨.leaf,by have : (FiniteRootedTree.leaf.order : ℕ) = 1 := rfl;omega⟩

theorem classOf_val (t : FiniteRootedTree) (ht : t.order.val ≤ p+1) :
    (classOf q hq p t).val = signature q hq (p+1) t := by simp [classOf,ht,Grid.classCode]

theorem classOf_rep (a : T q hq p) :
    classOf q hq p (rep q hq p a).val = a := by
  apply Subtype.ext
  rw [classOf_val _ _ _ _ (rep q hq p a).property]
  exact congrArg Subtype.val (rep_code q hq p a)

def height (a : T q hq p) : ℕ := treeHeight (rep q hq p a).val

theorem height_classOf (t : FiniteRootedTree) (ht : t.order.val ≤ p+1) :
    height q hq p (classOf q hq p t) = treeHeight t := by
  let a := classOf q hq p t
  change treeHeight (rep q hq p a).val = treeHeight t
  apply treeHeight_eq_of_signature q hq (p+1)
  · exact (treeHeight_lt_order _).trans_le (rep q hq p a).property
  · exact (treeHeight_lt_order t).trans_le ht
  · exact (congrArg Subtype.val (rep_code q hq p a)).trans (classOf_val q hq p t ht)

def mult (a b : T q hq p) : Fin q :=
  codeEmbed q (by omega) (p+1) a.val b.val

theorem mult_of_tree (t : FiniteRootedTree) (ht : t.order.val ≤ p+1) (b : T q hq p) :
    mult q hq p (classOf q hq p t) b = signature q hq (p+2) t b.val := by
  unfold mult
  rw [classOf_val _ _ _ _ ht]
  exact congrFun (signature_stable_height q hq (p+1) t
    ((treeHeight_lt_order t).trans_le ht)) b.val

theorem mult_rep (a b : T q hq p) :
    mult q hq p a b = signature q hq (p+2) (rep q hq p a).val b.val := by
  simpa only [classOf_rep] using mult_of_tree q hq p _ (rep q hq p a).property b

theorem embedded_zero_outside (a : T q hq p) (k : Code q (p+1))
    (hk : k ∉ Grid.RealizedCode q hq (p+1)) :
    (codeEmbed q (by omega) (p+1) a.val k).val = 0 := by
  classical
  letI : DecidableEq (Code q (p+1)) := Classical.decEq _
  let t := (rep q hq p a).val
  have ht : t.order.val ≤ p+1 := (rep q hq p a).property
  have he := congrArg Subtype.val (rep_code q hq p a)
  change signature q hq (p+1) t = a.val at he
  rw [←he]
  rw [signature_stable_height q hq (p+1) t ((treeHeight_lt_order t).trans_le ht)]
  change (reducedExponent q hq (((branches t).map (signature q hq (p+1))).count k)).val = 0
  apply (reducedExponent_eq_zero_iff q hq _).mpr
  apply List.count_eq_zero_of_not_mem
  intro hc
  obtain ⟨v,hv,hv'⟩ := List.mem_map.mp hc
  apply hk
  exact ⟨⟨v,(branch_order hv).le.trans ht⟩,hv'⟩

theorem mult_injective : Function.Injective (mult q hq p) := by
  classical
  intro a b he
  apply Subtype.ext
  apply (codeEmbed q (by omega) (p+1)).injective
  funext k
  by_cases hk : k ∈ Grid.RealizedCode q hq (p+1)
  · exact congrFun he ⟨k,hk⟩
  · apply Fin.ext
    rw [embedded_zero_outside q hq p a k hk,embedded_zero_outside q hq p b k hk]

theorem mult_child_zero (a b : T q hq p) (h : height q hq p a ≤ height q hq p b) :
    (mult q hq p a b).val = 0 := by
  classical
  letI : DecidableEq (Code q (p+1)) := Classical.decEq _
  rw [mult_rep]
  change (reducedExponent q hq (((branches (rep q hq p a).val).map
    (signature q hq (p+1))).count b.val)).val = 0
  apply (reducedExponent_eq_zero_iff q hq _).mpr
  apply List.count_eq_zero_of_not_mem
  intro hc
  obtain ⟨v,hv,hv'⟩ := List.mem_map.mp hc
  have ht : v.order.val ≤ p+1 := (branch_order hv).le.trans (rep q hq p a).property
  have he : classOf q hq p v = b := Subtype.ext ((classOf_val q hq p v ht).trans hv')
  have hh := branch_height_lt hv
  rw [←height_classOf q hq p v ht,he] at hh
  exact (not_lt_of_ge h hh)

theorem mult_height_witness (a b : T q hq p) (h : height q hq p a < height q hq p b) :
    ∃ j,height q hq p a ≤ height q hq p j ∧ 0 < (mult q hq p b j).val := by
  classical
  letI : DecidableEq (Code q (p+1)) := Classical.decEq _
  have hn : ¬ treeHeight (rep q hq p b).val ≤ height q hq p a := by
    change ¬ height q hq p b ≤ height q hq p a
    exact not_le_of_gt h
  rw [treeHeight_le_iff_branches] at hn
  push_neg at hn
  obtain ⟨v,hv,hh⟩ := hn
  have ht : v.order.val ≤ p+1 := (branch_order hv).le.trans (rep q hq p b).property
  refine ⟨classOf q hq p v,?_,?_⟩
  · rw [height_classOf _ _ _ _ ht]
    omega
  · rw [mult_rep]
    change 0 < (reducedExponent q hq (((branches (rep q hq p b).val).map
      (signature q hq (p+1))).count (classOf q hq p v).val)).val
    rw [classOf_val _ _ _ _ ht]
    have hm : 0 < ((branches (rep q hq p b).val).map (signature q hq (p+1))).count
        (signature q hq (p+1) v) := List.count_pos_iff.mpr (List.mem_map.mpr ⟨v,hv,rfl⟩)
    exact Nat.pos_of_ne_zero (fun hz => (Nat.ne_of_gt hm) ((reducedExponent_eq_zero_iff q hq _).mp hz))

/-- Restriction of the zero-extended exponent vectors to actual
classes retains the lower-set property, even for reduced signatures. -/
theorem mult_lower_closed (b : T q hq p) (a : T q hq p → Fin q)
    (ha : ∀ j,a j ≤ mult q hq p b j) :
    ∃ t,mult q hq p t = a ∧ height q hq p t ≤ height q hq p b := by
  classical
  let e := codeEmbed q (by omega) p
  let s (k : Code q p) : Fin q := if hk : e k ∈ Grid.RealizedCode q hq (p+1)
    then a ⟨e k,hk⟩ else ⟨0,by omega⟩
  have hsub (k : Code q p) : s k ≤ signature q hq (p+1) (rep q hq p b).val k := by
    by_cases hk : e k ∈ Grid.RealizedCode q hq (p+1)
    · have h := ha ⟨e k,hk⟩
      have he : mult q hq p b ⟨e k,hk⟩ = b.val k := by
        change extendVector e _ b.val (e k) = b.val k
        exact extendVector_at _ _ _ _
      rw [he] at h
      have hb := congrArg Subtype.val (rep_code q hq p b)
      change signature q hq (p+1) (rep q hq p b).val = b.val at hb
      rw [hb]
      simpa [s,hk] using h
    · simp only [s,dif_neg hk]
      exact Nat.zero_le _
  obtain ⟨u,hu,ho,hh⟩ := signature_lower_closed q hq p (rep q hq p b).val s hsub
  have ht : u.order.val ≤ p+1 := ho.trans (rep q hq p b).property
  refine ⟨classOf q hq p u,?_,?_⟩
  · funext j
    unfold mult
    rw [classOf_val _ _ _ _ ht,hu]
    change extendVector e _ s j.val = a j
    by_cases hj : j.val ∈ Set.range e
    · obtain ⟨k,hk⟩ := hj
      have hk' : e k ∈ Grid.RealizedCode q hq (p+1) := hk ▸ j.property
      simp only [←hk,extendVector_at,s,dif_pos hk']
      congr
    · have hz : mult q hq p b j = ⟨0,by omega⟩ := by
        change extendVector e _ b.val j.val = _
        simp [extendVector,hj]
      have hh := ha j
      rw [hz] at hh
      have hzero : a j = ⟨0,by omega⟩ := Fin.ext (Nat.eq_zero_of_le_zero hh)
      simp [extendVector,hj,hzero]
  · rw [height_classOf _ _ _ _ ht]
    exact hh

theorem mult_leaf (j : T q hq p) : (mult q hq p (classOf q hq p .leaf) j).val = 0 := by
  rw [mult_of_tree _ _ _ _ (by have : (FiniteRootedTree.leaf.order : ℕ)=1 := rfl;omega)]
  change (reducedExponent q hq 0).val = 0
  simp [reducedExponent]

/-- The root-product recursion holds on the common-cutoff class
multiplicities whenever the reduction preserves all powers paid
by the cutoff. This includes finite fields and large unit grids. -/
theorem mult_product {R : Type*} [CommRing R]
    (hpow : ∀ (v : R) m,m ≤ p → v^(reducedExponent q hq m).val=v^m)
    (t u : FiniteRootedTree) (ht : (t ◂ u).order.val ≤ p+1)
    (j : T q hq p) (v : R) :
    v^(mult q hq p (classOf q hq p (t ◂ u)) j).val =
      v^(mult q hq p (classOf q hq p t) j).val *
        (if j=classOf q hq p u then v else 1) := by
  classical
  letI : DecidableEq (Code q (p+1)) := Classical.decEq _
  have ht' : t.order.val ≤ p+1 := by
    simp only [order,PNat.add_coe] at ht
    omega
  have hu' : u.order.val ≤ p+1 := by
    simp only [order,PNat.add_coe] at ht
    omega
  rw [mult_of_tree _ _ _ _ ht,mult_of_tree _ _ _ _ ht']
  change v^(reducedExponent q hq (((branches (t ◂ u)).map
    (signature q hq (p+1))).count j.val)).val =
      v^(reducedExponent q hq (((branches t).map
        (signature q hq (p+1))).count j.val)).val * _
  have hb (w : FiniteRootedTree) (hw : w.order.val ≤ p+1) :
      ((branches w).map (signature q hq (p+1))).count j.val ≤ p := by
    have hc : ((branches w).map (signature q hq (p+1))).count j.val ≤
        ((branches w).map (signature q hq (p+1))).length := List.count_le_length
    have hn := branches_length w
    simp only [List.length_map] at hc
    omega
  rw [hpow _ _ (hb _ ht),hpow _ _ (hb _ ht')]
  simp only [branches,List.map_cons,List.count_cons,beq_iff_eq,pow_add]
  have he : signature q hq (p+1) u = j.val ↔ j = classOf q hq p u := by
    rw [←classOf_val q hq p u hu']
    exact ⟨fun h => Subtype.ext h.symm,fun h => congrArg Subtype.val h.symm⟩
  by_cases h : j = classOf q hq p u
  · simp [h,he.mpr h]
  · have hn : ¬signature q hq (p+1) u = j.val := fun heq => h (he.mp heq)
    simp [h,hn]


section Ring
variable {R : Type*} [CommRing R] [Nontrivial R]

/-- Sharp universal explicit width over a nonzero commutative ring
with a unit-separated grid and the appropriate finite-prefix power
identity. The index set consists exactly of the realized codes. -/
theorem optimal_height_grid (x : Fin q → R)
    (xzero : ∀ i : Fin q,i.val = 0 → x i = 0)
    (hx : ∀ i j,i ≠ j → IsUnit (x j-x i))
    (hpow : ∀ (v : R) m,m ≤ p → v^(reducedExponent q hq m).val=v^m) :
    ∃ A : Matrix (Fin (Nat.card (T q hq p))) (Fin (Nat.card (T q hq p))) R,
      (∀ i j,i ≤ j → A i j=0) ∧
      (PrefixRowModule.outputMap A (p+1)).range = PrefixRowModule.feasible R (p+1) := by
  classical
  letI : Fintype (T q hq p) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  obtain ⟨A,hA,hout⟩ := HeightGridAssembly.exists_lowerSet_height_grid (p+1)
    (height q hq p) (mult q hq p) x xzero hx (mult_injective q hq p)
    (mult_lower_closed q hq p) (mult_child_zero q hq p) (mult_height_witness q hq p)
    (classOf q hq p) (mult_leaf q hq p) (fun t u ht j v => by
      by_cases h : j=classOf q hq p u <;> simpa [h] using mult_product q hq p hpow t u ht j v)
  have he : PrefixRowModule.feasible R (p+1) = (Grid.classPull (R:=R) q hq (p+1)).range := by
    rw [Grid.classPull_range]
    exact Grid.feasible_eq_code_range q hq x (CoverGrid.vandermonde_det_unit_of_differences x hx)
      (p+1) (fun v m hm => hpow v m (Nat.le_of_lt_succ hm))
  refine ⟨A,hA,le_antisymm ?_ ?_⟩
  · rintro _ ⟨b,rfl⟩
    exact PrefixRowModule.outputPrefix_mem A b (p+1)
  · rw [he]
    rintro _ ⟨f,rfl⟩
    obtain ⟨b,hb⟩ := hout f
    refine ⟨b,funext fun t => ?_⟩
    change b ⬝ᵥ Φ t.val A = f (Grid.classCode q hq (p+1) t)
    rw [hb t.val t.property]
    congr 1
    exact Subtype.ext (classOf_val q hq p t.val t.property)


/-- Translation of a universal stage matrix preserves universality
without increasing its width. -/
theorem universal_shift {s k : ℕ} (A : Matrix (Fin s) (Fin s) R) (a : R)
    (hA : (PrefixRowModule.outputMap A k).range = PrefixRowModule.feasible R k) :
    (PrefixRowModule.outputMap (A+a • 1) k).range = PrefixRowModule.feasible R k := by
  classical
  apply le_antisymm
  · rintro _ ⟨b,rfl⟩
    exact PrefixRowModule.outputPrefix_mem _ b k
  · intro f hf
    obtain ⟨n,C,d,hf'⟩ := (PrefixRowModule.realizable_iff_mem f).mpr hf
    let D := C+(-a) • 1
    have hd : PrefixRowModule.outputPrefix D d k ∈ (PrefixRowModule.outputMap A k).range := by
      rw [hA]
      exact PrefixRowModule.outputPrefix_mem D d k
    obtain ⟨b,hb⟩ := hd
    refine ⟨b,funext fun t => ?_⟩
    have hh : ∀ u : FiniteRootedTree,u.order.val ≤ k →
        b ⬝ᵥ Φ u A=d ⬝ᵥ Φ u D := fun u hu => congrFun hb ⟨u,hu⟩
    have hshift := FilteredShift.transform_prefix R a _ _ k hh t.val t.property
    rw [DiagonalTreeShift.transform_tableau_output,DiagonalTreeShift.transform_tableau_output] at hshift
    change b ⬝ᵥ Φ t.val (A+a • 1) = f t
    have hD : D+a • 1 = C := by
      change C+(-a) • 1+a • 1 = C
      rw [add_assoc,←add_smul,neg_add_cancel,zero_smul,add_zero]
    rw [hD] at hshift
    exact hshift.trans (congrFun hf' t)

theorem optimal_height_grid_sdirk (x : Fin q → R)
    (xzero : ∀ i : Fin q,i.val = 0 → x i = 0)
    (hx : ∀ i j,i ≠ j → IsUnit (x j-x i))
    (hpow : ∀ (v : R) m,m ≤ p → v^(reducedExponent q hq m).val=v^m) (a : R) :
    ∃ A : Matrix (Fin (Nat.card (T q hq p))) (Fin (Nat.card (T q hq p))) R,
      (∀ i j,i < j → A i j=0) ∧ (∀ i,A i i=a) ∧
      (PrefixRowModule.outputMap A (p+1)).range = PrefixRowModule.feasible R (p+1) := by
  classical
  obtain ⟨A,hA,hout⟩ := optimal_height_grid q hq p x xzero hx hpow
  refine ⟨A+a • 1,?_,?_,universal_shift A a hout⟩
  · intro i j hij
    change A i j + a * (1 : Matrix (Fin (Nat.card (T q hq p))) (Fin (Nat.card (T q hq p))) R) i j = 0
    rw [hA i j hij.le,Matrix.one_apply_ne hij.ne,mul_zero,add_zero]
  · intro i
    change A i i + a * (1 : Matrix (Fin (Nat.card (T q hq p))) (Fin (Nat.card (T q hq p))) R) i i = a
    rw [hA i i le_rfl,Matrix.one_apply_eq,mul_one,zero_add]

/-- A unit-grid of at least the order cutoff suffices; translate to
make the first coordinate zero before applying the height theorem. -/
theorem ordinary_width_upper_ring (k : ℕ) (hk : 0 < k)
    (x : Fin (Ordinary.gridSize k) → R)
    (hx : ∀ i j,i ≠ j → IsUnit (x j-x i)) (a : R) :
    ∃ A : Matrix (Fin (Nat.card (Ordinary.OrdinaryCode k))) (Fin (Nat.card (Ordinary.OrdinaryCode k))) R,
      (∀ i j,i < j → A i j=0) ∧ (∀ i,A i i=a) ∧
      (PrefixRowModule.outputMap A k).range = PrefixRowModule.feasible R k := by
  obtain ⟨n,rfl⟩ : ∃ n,k=n+1 := ⟨k-1,by omega⟩
  let d := Ordinary.gridSize (n+1)
  let y : Fin d → R := fun i => x i-x ⟨0,by have := Ordinary.gridSize_large (n+1);omega⟩
  have hy0 (i : Fin d) (hi : i.val=0) : y i=0 := by
    have he : i=⟨0,by have := Ordinary.gridSize_large (n+1);omega⟩ := Fin.ext hi
    simp [y,he]
  have hy (i j : Fin d) (hij : i ≠ j) : IsUnit (y j-y i) := by
    have he : y j-y i=x j-x i := by simp [y]
    rw [he]
    exact hx i j hij
  exact optimal_height_grid_sdirk d (Ordinary.gridSize_large (n+1)) n y hy0 hy
    (fun v m hm => congrArg (fun e : ℕ => v^e)
      (Ordinary.reducedExponent_eq_of_lt d (Ordinary.gridSize_large (n+1)) m
        (by unfold d Ordinary.gridSize;omega))) a


/-- The factorial-admissible integer grid gives an optimal common-
diagonal stage matrix over arbitrary commutative rings. -/
theorem ordinary_width_upper_ring_of_factorial_unit (k : ℕ) (hk : 0 < k)
    (hfac : IsUnit ((k-1).factorial : R)) (a : R) :
    ∃ A : Matrix (Fin (Nat.card (Ordinary.OrdinaryCode k))) (Fin (Nat.card (Ordinary.OrdinaryCode k))) R,
      (∀ i j,i < j → A i j=0) ∧ (∀ i,A i i=a) ∧
      (PrefixRowModule.outputMap A k).range = PrefixRowModule.feasible R k := by
  let x : Fin (Ordinary.gridSize k) → R := fun i => i.val
  have hdet : IsUnit (Matrix.vandermonde x).det := Ordinary.integer_grid_unit k hfac
  rw [Matrix.det_vandermonde,IsUnit.prod_univ_iff] at hdet
  have hpos (i j : Fin (Ordinary.gridSize k)) (hij : i < j) : IsUnit (x j-x i) :=
    (IsUnit.prod_iff.mp (hdet i)) j (Finset.mem_Ioi.mpr hij)
  apply ordinary_width_upper_ring k hk x _ a
  intro i j hij
  rcases lt_or_gt_of_ne hij with h|h
  · exact hpos i j h
  · simpa only [neg_sub] using (hpos j i h).neg

theorem ordinary_width_lower_ring_of_factorial_unit (k s : ℕ)
    (hfac : IsUnit ((k-1).factorial : R)) (A : Matrix (Fin s) (Fin s) R)
    (h : (PrefixRowModule.outputMap A k).range = PrefixRowModule.feasible R k) :
    Nat.card (Ordinary.OrdinaryCode k) ≤ s :=
  Ordinary.ordinary_width_lower_ring k s _ (Ordinary.integer_grid_unit k hfac) A h

end Ring

end
end RKResearch.Certified.SignatureHeightModel
