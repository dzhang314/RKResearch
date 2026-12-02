module

public import ERK12WidthEighteenNonalignedClockFibers
public import ERK12WidthEighteenLatestPaidRead
public import RKCert.ReviewedNative.GradedProducts

@[expose] public section

/-! # The one-clock first residual is a true physical pair contrast -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- At exact rank, the single original first residual defines the
whole numerical grade-ten column space as its kernel. -/
theorem actual_minimum_nonaligned_tree_ten_kernel
    (strict : ∀ i j, i ≤ j → A i j = 0)
    (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6 = 6)
    (nonaligned : firstSeed A b ≠ 0) {v : Fin 18 → K}
    (zero : row (firstSeed A b) v = 0) : v ∈ treeSpace A 10 := by
  have full := (actual_minimum_nonaligned_tree_ten strict ho f6 nonaligned).2
  rw [← annih_annih (treeSpace A 10)]
  apply mem_annih.mpr
  intro z hz
  rw [← full] at hz
  change z ∈ K ∙ firstSeed A b at hz
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hz
  simp only [row_apply,dotProduct] at zero ⊢
  calc
    _ = a * ∑ i, firstSeed A b i * v i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.smul_apply,smul_eq_mul]
      ac_rfl
    _ = 0 := by rw [zero,mul_zero]

omit [CharZero K] in
private theorem coordinate_apply_eq (i : Fin 18) : coordinate (K:=K) i i = 1 := by
  classical
  simp [coordinate]

omit [CharZero K] in
private theorem coordinate_apply_ne {i j : Fin 18} (ne : j ≠ i) :
    coordinate (K:=K) i j = 0 := by
  classical
  simp [coordinate,ne]

/-- On a genuine single numerical clock, three active coordinates of
the initial residual cannot coexist when the next reverse room
escapes the clock. The two tests overlap at exactly one coordinate. -/
theorem actual_minimum_nonaligned_one_clock_no_three
    (strict : ∀ i j, i ≤ j → A i j = 0)
    (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6 = 6)
    (nonaligned : firstSeed A b ≠ 0)
    (escape : ¬ (back A b 1).map (diag (reflectedClock A)) ≤ back A b 1)
    (x : K) (localized : ∀ i, firstSeed A b i ≠ 0 → nodes A i = x)
    {i j k : Fin 18} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ni : firstSeed A b i ≠ 0) (nj : firstSeed A b j ≠ 0)
    (nk : firstSeed A b k ≠ 0) : False := by
  let r := firstSeed A b
  let u := r j • coordinate (K:=K) i - r i • coordinate j
  let v := r k • coordinate (K:=K) i - r i • coordinate k
  have bal (t : Fin 18) : row r (r t • coordinate i - r i • coordinate t) = 0 := by
    rw [map_sub,map_smul,map_smul,row_coordinate,row_coordinate]
    simp only [smul_eq_mul,mul_comm,sub_self]
  have hu : u ∈ treeSpace A 10 :=
    actual_minimum_nonaligned_tree_ten_kernel strict ho f6 nonaligned (bal j)
  have hv : v ∈ treeSpace A 10 :=
    actual_minimum_nonaligned_tree_ten_kernel strict ho f6 nonaligned (bal k)
  obtain ⟨U,hU,hUread⟩ := actual_minimum_nonaligned_grade_ten_fibre_lift
    strict ho f6 nonaligned escape x hu
  obtain ⟨V,hV,hVread⟩ := actual_minimum_nonaligned_grade_ten_fibre_lift
    strict ho f6 nonaligned escape x hv
  have paid : r ∈ annih (treeSpace A 10) := reflectedStageRow_annih ho 10 0 (by decide)
  have pay : row r (U * V) = 0 :=
    mem_annih.mp paid _ (treeSpace_mul hU hV)
  have transfer : row r (U * V) = row r (u * v) := by
    simp only [row_apply,dotProduct,Pi.mul_apply]
    apply Finset.sum_congr rfl
    intro t _
    by_cases silent : r t = 0
    · simp only [silent,zero_mul]
    · rw [hUread t (localized t silent),hVread t (localized t silent)]
  have product : u * v = (r j * r k) • coordinate i := by
    funext t
    by_cases ti : t = i
    · subst t
      simp only [u,v,Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,coordinate_apply_eq,
        coordinate_apply_ne ij,coordinate_apply_ne ik,mul_zero,mul_one,sub_zero]
    · by_cases tj : t = j
      · subst t
        simp only [u,v,Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,coordinate_apply_ne ti,
          coordinate_apply_ne jk,mul_zero,sub_self,mul_zero]
      · by_cases tk : t = k
        · subst t
          simp only [u,v,Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,coordinate_apply_ne ti,
            coordinate_apply_ne jk.symm,mul_zero,sub_self,zero_mul]
        · simp only [u,v,Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,coordinate_apply_ne ti,
            coordinate_apply_ne tj,coordinate_apply_ne tk,mul_zero,sub_self]
  rw [transfer,product,map_smul,row_coordinate,smul_eq_mul] at pay
  exact (mul_ne_zero (mul_ne_zero nj nk) ni) pay

/-- The two equal-clock rows are distinct original physical rows;
their true numerical profiles agree through size eleven. The later
row is originally live, even if the earlier row is raw. -/
theorem actual_minimum_nonaligned_one_clock_pair
    (strict : ∀ i j, i ≤ j → A i j = 0)
    (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6 = 6)
    (nonaligned : firstSeed A b ≠ 0)
    (escape : ¬ (back A b 1).map (diag (reflectedClock A)) ≤ back A b 1)
    (x : K) (localized : ∀ i, firstSeed A b i ≠ 0 → nodes A i = x) :
    ∃ i j : Fin 18, i < j ∧ b j ≠ 0 ∧
      nodes A i = x ∧ nodes A j = x ∧ firstSeed A b i ≠ 0 ∧
      firstSeed A b i = -firstSeed A b j ∧
      (∀ k, k ≠ i → k ≠ j → firstSeed A b k = 0) ∧
      ∀ v ∈ treeSpace A 10, v i = v j := by
  classical
  let r := firstSeed A b
  obtain ⟨j,nj,bj,last⟩ := actual_width_eighteen_latest_first_seed_live strict ho nonaligned
  have paid : r ∈ annih (treeSpace A 10) := reflectedStageRow_annih ho 10 0 (by decide)
  have one : (1 : Fin 18 → K) ∈ treeSpace A 10 := by
    change Φ FiniteRootedTree.leaf A ∈ _
    exact Φ_mem_treeSpace _ _ (by decide)
  have rr : row r (1 : Fin 18 → K) = 0 := mem_annih.mp paid _ one
  have other : ∃ i, i ≠ j ∧ r i ≠ 0 := by
    by_contra none
    have off (i : Fin 18) (ij : i ≠ j) : r i = 0 := by
      by_contra ni
      exact none ⟨i,ij,ni⟩
    simp only [row_apply,dotProduct,Pi.one_apply,mul_one] at rr
    have s : (∑ i : Fin 18,r i) = r j :=
      Finset.sum_eq_single j (fun i _ ne => off i ne) (by simp)
    exact nj (s.symm.trans rr)
  obtain ⟨i,ij,ni⟩ := other
  have earlier : i < j := by
    by_contra! after
    exact ni (last i (lt_of_le_of_ne after ij.symm))
  have off (k : Fin 18) (ki : k ≠ i) (kj : k ≠ j) : r k = 0 := by
    by_contra nk
    exact actual_minimum_nonaligned_one_clock_no_three strict ho f6 nonaligned escape x
      localized ij ki.symm kj.symm ni nj nk
  have vec : r = r i • coordinate i + r j • coordinate j := by
    funext k
    by_cases ki : k = i
    · subst k
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,coordinate_apply_eq,
        coordinate_apply_ne ij,mul_one,mul_zero,add_zero]
    · by_cases kj : k = j
      · subst k
        simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,coordinate_apply_eq,
          coordinate_apply_ne ij.symm,mul_one,mul_zero,zero_add]
      · simp only [off k ki kj,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
          coordinate_apply_ne ki,coordinate_apply_ne kj,mul_zero,add_zero]
  have rowpair (v : Fin 18 → K) : row r v = r i * v i + r j * v j := by
    calc
      row r v = row v r := by simp only [row_apply,dotProduct_comm]
      _ = r i * v i + r j * v j := by
        conv_lhs => rw [vec]
        simp only [map_add,map_smul,row_coordinate,smul_eq_mul]
  have neg : r i = -r j := by
    simp only [rowpair,Pi.one_apply,mul_one] at rr
    exact eq_neg_of_add_eq_zero_left rr
  refine ⟨i,j,earlier,bj,localized i ni,localized j nj,ni,neg,off,?_⟩
  intro v hv
  have h := mem_annih.mp paid _ hv
  rw [rowpair] at h
  have h' : r i * (v i - v j) = 0 := by
    simpa only [mul_sub,neg,neg_mul,sub_neg_eq_add] using h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left ni)

#print axioms actual_minimum_nonaligned_tree_ten_kernel
#print axioms actual_minimum_nonaligned_one_clock_no_three
#print axioms actual_minimum_nonaligned_one_clock_pair

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
