module

public import ERK12WidthEighteenTwoClockSelector
public import RKClockInvariantTwoSupport
public import RKCert.ReviewedNative.GradedProducts

@[expose] public section

/-! # The invariant second room splits into two original pair contrasts -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module RKCert.Endpoint
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

private theorem coord_same (i : Fin 18) : coordinate (K:=K) i i = 1 := by
  classical
  simp [coordinate]

private theorem coord_off {i j : Fin 18} (ne : j ≠ i) : coordinate (K:=K) i j = 0 := by
  classical
  simp [coordinate,ne]

private theorem of_two_annihilations {S : Submodule K (Fin 18 → K)}
    {a b v : Fin 18 → K} (shape : annih S = K ∙ a ⊔ K ∙ b)
    (zeroA : row a v=0) (zeroB : row b v=0) : v ∈ S := by
  rw [←annih_annih S,shape]
  apply mem_annih.mpr
  intro z hz
  obtain ⟨_,ha,_,hb,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨α,rfl⟩ := Submodule.mem_span_singleton.mp ha
  obtain ⟨β,rfl⟩ := Submodule.mem_span_singleton.mp hb
  have sym (q w : Fin 18 → K) : row q w = row w q := by
    simp only [row_apply,dotProduct_comm]
  have az : row v a = 0 := (sym v a).trans zeroA
  have bz : row v b = 0 := (sym v b).trans zeroB
  simp only [map_add,map_smul,az,bz,smul_zero,add_zero]

private theorem coord_overlap {r : Fin 18 → K} {i j k : Fin 18}
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    (r j • coordinate (K:=K) i - r i • coordinate (K:=K) j) *
      (r k • coordinate (K:=K) i - r i • coordinate (K:=K) k) =
        (r j*r k) • coordinate (K:=K) i := by
  funext t
  by_cases ti : t = i
  · subst t
    simp only [Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,coord_same,coord_off ij,
      coord_off ik,mul_one,mul_zero,sub_zero]
  · by_cases tj : t = j
    · subst t
      simp only [Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,coord_off ti,
        coord_off jk,mul_zero,sub_self]
    · by_cases tk : t = k
      · subst t
        simp only [Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,coord_off ti,
          coord_off jk.symm,mul_zero,sub_self,zero_mul]
      · simp only [Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,coord_off ti,
          coord_off tj,coord_off tk,mul_zero,sub_self]

variable [CharZero K]

private theorem localized_no_three
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6 = 6) (nonaligned : firstSeed A b ≠ 0)
    {x y : K} (xy : x ≠ y)
    (span : annih (treeSpace A 9) =
      K ∙ blockMask (nodes A) x (firstSeed A b) ⊔
      K ∙ blockMask (nodes A) y (firstSeed A b))
    (supportTwo : ∀ k, nodes A k ≠ x → nodes A k ≠ y → firstSeed A b k=0)
    {i j k : Fin 18} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ni : blockMask (nodes A) x (firstSeed A b) i ≠ 0)
    (nj : blockMask (nodes A) x (firstSeed A b) j ≠ 0)
    (nk : blockMask (nodes A) x (firstSeed A b) k ≠ 0) : False := by
  classical
  let r := firstSeed A b
  let X := blockMask (nodes A) x r
  let Y := blockMask (nodes A) y r
  have atX (t : Fin 18) (active : X t ≠ 0) : nodes A t = x := by
    by_contra n
    exact active (by simp [X,blockMask,n])
  have Yzero (t : Fin 18) (active : X t ≠ 0) : Y t = 0 := by
    simp [Y,blockMask,atX t active,xy]
  let u := X j • coordinate (K:=K) i - X i • coordinate j
  let v := X k • coordinate (K:=K) i - X i • coordinate k
  have ok (t : Fin 18) (nt : X t ≠ 0) :
      (X t • coordinate i - X i • coordinate t) ∈ treeSpace A 9 := by
    apply of_two_annihilations span
    · change row X (X t • coordinate i - X i • coordinate t)=0
      rw [map_sub,map_smul,map_smul,row_coordinate,row_coordinate]
      simp only [smul_eq_mul,mul_comm,sub_self]
    · change row Y (X t • coordinate i - X i • coordinate t) = 0
      simp only [map_sub,map_smul,row_coordinate,Yzero i ni,Yzero t nt,smul_zero,sub_self]
  obtain ⟨u₅,hu,up⟩ := actual_minimum_nonaligned_grade_nine_fibre_lift
    strict ho f6 nonaligned x (ok j nj)
  obtain ⟨v₅,hv,vp⟩ := actual_minimum_nonaligned_grade_nine_fibre_lift
    strict ho f6 nonaligned x (ok k nk)
  obtain ⟨U,HU,Ux,Uy⟩ := actual_minimum_grade_five_select_two_clocks strict ho f6 xy hu
  obtain ⟨V,HV,Vx,Vy⟩ := actual_minimum_grade_five_select_two_clocks strict ho f6 xy hv
  have pay : r ∈ annih (treeSpace A 10) := reflectedStageRow_annih ho 10 0 (by decide)
  have h := mem_annih.mp pay _ (treeSpace_mul HU HV)
  have p : u*v=(X j*X k) • coordinate i := coord_overlap ij ik jk
  have tr : row r (U*V) = row r (u*v) := by
    simp only [row_apply,dotProduct]
    apply Finset.sum_congr rfl
    intro t _
    by_cases cx : nodes A t = x
    · simp only [Pi.mul_apply,Ux t cx,Vx t cx,up t cx,vp t cx,u,v]
    · by_cases cy : nodes A t = y
      · have ti : t ≠ i := fun eq => cx (eq ▸ atX i ni)
        have left : (U*V) t = 0 := by simp only [Pi.mul_apply,Uy t cy,Vy t cy,mul_zero]
        have right : (u*v) t = 0 := by rw [p,Pi.smul_apply,coord_off ti,smul_zero]
        rw [left,right]
      · simp only [show r t=0 from supportTwo t cx cy,zero_mul]
  rw [tr,p,map_smul,row_coordinate,smul_eq_mul] at h
  have re : X i = r i := by simp [X,blockMask,atX i ni]
  have ri : r i ≠ 0 := fun z => ni (re.trans z)
  exact (mul_ne_zero (mul_ne_zero nj nk) ri) h

/-- Repeated profiles are literal chronological physical pairs, not
pooled weights. A component is zero away from the displayed indices. -/
def PhysicalGradeNinePair (A : Matrix (Fin 18) (Fin 18) K)
    (r : Fin 18 → K) (x : K) : Prop :=
  ∃ i j : Fin 18, i < j ∧ nodes A i = x ∧ nodes A j = x ∧
    r i ≠ 0 ∧ r j ≠ 0 ∧ r i = -r j ∧
    (∀ k, k ≠ i → k ≠ j → r k = 0) ∧
    ∀ v ∈ treeSpace A 9, v i = v j

private theorem one_component_pair
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6 = 6) (nonaligned : firstSeed A b ≠ 0)
    {x y : K} (xy : x ≠ y)
    (span : annih (treeSpace A 9) =
      K ∙ blockMask (nodes A) x (firstSeed A b) ⊔
      K ∙ blockMask (nodes A) y (firstSeed A b))
    (supportTwo : ∀ k, nodes A k ≠ x → nodes A k ≠ y → firstSeed A b k=0)
    (nonzero : blockMask (nodes A) x (firstSeed A b) ≠ 0) :
    PhysicalGradeNinePair A (blockMask (nodes A) x (firstSeed A b)) x := by
  classical
  let r := blockMask (nodes A) x (firstSeed A b)
  have atX (t : Fin 18) (active : r t ≠ 0) : nodes A t = x := by
    by_contra n
    exact active (by simp [r,blockMask,n])
  have paid : r ∈ annih (treeSpace A 9) := by
    rw [span]
    exact (show K ∙ r ≤ K ∙ r ⊔ K ∙ blockMask (nodes A) y (firstSeed A b)
      from le_sup_left) (Submodule.mem_span_singleton_self _)
  have one : (1 : Fin 18 → K) ∈ treeSpace A 9 := by
    change Φ FiniteRootedTree.leaf A ∈ _
    exact Φ_mem_treeSpace _ _ (by decide)
  have row1 : row r (1 : Fin 18 → K) = 0 := mem_annih.mp paid _ one
  let S := (Finset.univ : Finset (Fin 18)).filter (fun i => r i ≠ 0)
  have ne : S.Nonempty := by
    by_contra none
    apply nonzero
    funext i
    change r i = 0
    by_contra ni
    exact none ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,ni⟩⟩
  let j := S.max' ne
  have nj : r j ≠ 0 := (Finset.mem_filter.mp (S.max'_mem ne)).2
  have other : ∃ i, i ≠ j ∧ r i ≠ 0 := by
    by_contra none
    have off (i : Fin 18) (ij : i ≠ j) : r i=0 := by
      by_contra ni
      exact none ⟨i,ij,ni⟩
    simp only [row_apply,dotProduct,Pi.one_apply,mul_one] at row1
    have s : (∑ i : Fin 18, r i) = r j :=
      Finset.sum_eq_single j (fun i _ neq => off i neq) (by simp)
    exact nj (s.symm.trans row1)
  obtain ⟨i,ij,ni⟩ := other
  have earlier : i < j := lt_of_le_of_ne
    (S.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,ni⟩)) ij
  have off (k : Fin 18) (ki : k ≠ i) (kj : k ≠ j) : r k=0 := by
    by_contra nk
    exact localized_no_three strict ho f6 nonaligned xy span supportTwo ij ki.symm kj.symm ni nj nk
  have vec : r = r i • coordinate i+r j • coordinate j := by
    funext k
    by_cases ki : k=i
    · subst k
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,coord_same,coord_off ij,mul_one,mul_zero,add_zero]
    · by_cases kj : k=j
      · subst k
        simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,coord_same,coord_off ij.symm,
          mul_one,mul_zero,zero_add]
      · simp only [off k ki kj,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
          coord_off ki,coord_off kj,mul_zero,add_zero]
  have rp (v : Fin 18 → K) : row r v = r i*v i+r j*v j := by
    rw [row_apply,dotProduct_comm,←row_apply]
    conv_lhs => rw [vec]
    simp only [map_add,map_smul,row_coordinate,smul_eq_mul]
  have neg : r i= -r j := by
    simp only [rp,Pi.one_apply,mul_one] at row1
    exact eq_neg_of_add_eq_zero_left row1
  refine ⟨i,j,earlier,atX i ni,atX j nj,ni,nj,neg,off,?_⟩
  intro v hv
  have h := mem_annih.mp paid _ hv
  rw [rp] at h
  have z : r i * (v i-v j) = 0 := by
    simpa only [mul_sub,neg,neg_mul,sub_neg_eq_add] using h
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left ni)

/-- Under non-eigenvector minimum nonalignment and an invariant second
room, the first residual is the sum of two exact physical pair contrasts
on different clocks. The equalities of genuine profiles are paid through
size ten, not size eleven. -/
theorem actual_minimum_nonaligned_invariant_two_clock_pairs
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6 = 6) (nonaligned : firstSeed A b ≠ 0)
    (noEigen : ∀ x : K, diag (nodes A) (firstSeed A b) ≠ x • firstSeed A b)
    (stable : (back A b 1).map (diag (nodes A)) ≤ back A b 1) :
    ∃ x y : K, x ≠ y ∧
      (∀ k, nodes A k ≠ x → nodes A k ≠ y → firstSeed A b k=0) ∧
      back A b 1 = K ∙ blockMask (nodes A) x (firstSeed A b) ⊔
        K ∙ blockMask (nodes A) y (firstSeed A b) ∧
      PhysicalGradeNinePair A (blockMask (nodes A) x (firstSeed A b)) x ∧
      PhysicalGradeNinePair A (blockMask (nodes A) y (firstSeed A b)) y := by
  classical
  have T := actual_minimum_nonaligned_clock_tight strict ho f6 nonaligned
  have rank := (T.measured.flagExact 1 (by decide)).2.1
  rw [first_dim_one nonaligned] at rank
  have mem0 : firstSeed A b ∈ back A b 0 := Submodule.mem_span_singleton_self _
  have mem := adjointFlag_le_succ (pairCredit A b) 0 mem0
  obtain ⟨i,j,ni,nj,diff⟩ := non_eigen_has_two_active_clocks nonaligned noEigen
  obtain ⟨shape,supportTwo⟩ := invariant_plane_clock_split rank stable mem diff ni nj
  have sx : blockMask (nodes A) (nodes A i) (firstSeed A b) ≠ 0 := by
    intro z
    exact ni (by simpa [blockMask] using congrFun z i)
  have sy : blockMask (nodes A) (nodes A j) (firstSeed A b) ≠ 0 := by
    intro z
    exact nj (by simpa [blockMask] using congrFun z j)
  have ann := T.backOne.symm.trans shape
  refine ⟨nodes A i,nodes A j,diff,supportTwo,shape,?_⟩
  exact ⟨one_component_pair strict ho f6 nonaligned diff ann supportTwo sx,
    one_component_pair strict ho f6 nonaligned diff.symm (by simpa only [sup_comm] using ann)
      (fun k ky kx => supportTwo k kx ky) sy⟩

#print axioms actual_minimum_nonaligned_invariant_two_clock_pairs

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
