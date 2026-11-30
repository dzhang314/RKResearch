module
public import ERK12WidthEighteenCounts
public import RKCert.ReviewedNative.ERKCharZero
public import RKCert.ReviewedNative.GradedProducts
public import RKCert.ReviewedNative.ReverseMeasuredCapacity
public import RKCert.ReviewedNative.TerminalCapacity

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Module Reverse
open scoped Matrix

noncomputable section

variable {ι K : Type*} [Fintype ι] [Field K]

/-- Actual physical zero-weight coordinate space. -/
abbrev ghostSpace (b : ι → K) : Submodule K (ι → K) := LinearMap.ker (diag b)

omit [Fintype ι] in
theorem mem_ghostSpace {b v : ι→K} :
    v∈ghostSpace b ↔ ∀ i,b i*v i=0 := by
  rw [ghostSpace,LinearMap.mem_ker]
  constructor
  · intro h i
    simpa only [diag_apply,Pi.zero_apply] using congrFun h i
  · intro h
    funext i
    simpa only [diag_apply,Pi.zero_apply] using h i

/-- Mixed rooted product payment gives the whole weighted pure image,
not only the individual generating defects. -/
theorem paid_pure_weighted_image {A : Matrix ι ι K} {b : ι→K} {p m n : ℕ}
    (ho : HasOrder p A b) (pay : m+n+1≤p) :
    (zeroSpace A m).map (diag b) ≤ annih (treeSpace A n) := by
  rintro _ ⟨u,hu,rfl⟩
  apply mem_annih.mpr
  intro v hv
  rw [show diag b u=diag u b by ext i; simp only [diag_apply,mul_comm],row_diag]
  have h := probe_zeroSpace (k:=0) ho (by omega)
    (zeroSpace_mul_treeSpace ho (by omega) hu hv)
  change probe A b 0 (diag u v)=0 at h
  simpa only [probe,pow_zero,mul_one] using h

/-- Rank-nullity on the literal weight diagonal restricted to an actual
subspace. No assumption is made that any weight is positive or invertible. -/
theorem weighted_image_add_ghost_rank (b : ι → K) (V : Submodule K (ι→K)) :
    finrank K (V.map (diag b)) + finrank K (V ⊓ ghostSpace b : Submodule K (ι→K)) =
      finrank K V := by
  have h := ((diag b).domRestrict V).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,
    ← Submodule.finrank_map_subtype_eq V (LinearMap.ker ((diag b).domRestrict V)),
    LinearMap.ker_domRestrict, Submodule.map_comap_subtype] at h
  exact h

variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

abbrev WidthPureRank (A : Matrix (Fin 18) (Fin 18) K) (j : ℕ) := finrank K (zeroSpace A j)
abbrev WidthTreeRank (A : Matrix (Fin 18) (Fin 18) K) (j : ℕ) := finrank K (treeSpace A j)
abbrev WidthGhostRank (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K) (j : ℕ) :=
  finrank K (zeroSpace A j ⊓ ghostSpace b : Submodule K (Fin 18→K))

structure ActualWidthFrame (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K) : Prop where
  five : 5≤WidthPureRank A 5
  grow : WidthPureRank A 5+1≤WidthPureRank A 6
  cap : WidthPureRank A 6+finrank K (back A b 0)≤7
  numerical5 : WidthTreeRank A 5=6+WidthPureRank A 5
  numerical6 : WidthTreeRank A 6=7+WidthPureRank A 6
  ghost : WidthPureRank A 5+WidthPureRank A 6≤11+WidthGhostRank A b 5

/-- Exact measured ingress, including the initial reverse rank and the
pure ghost debit, directly from the original ordinary order. -/
theorem actual_width_eighteen_frame [CharZero K]
    (ha : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) : ActualWidthFrame A b := by
  have h5 := grade_five_surplus_of_reviewed_order ha ho (by decide)
  have h6 := erk_paid_rank_interval ha ho (a:=5) (q:=6) (by decide) (by decide) (by decide)
  have cap := erk_even_midpoint_budget ha ho (q:=6) (by decide) (by decide)
  have e5 : WidthTreeRank A 5=6+WidthPureRank A 5 :=
    erk_midpoint_tree_rank ha ho (q:=5) (by decide) (by decide)
  have e6 : WidthTreeRank A 6=7+WidthPureRank A 6 :=
    erk_midpoint_tree_rank ha ho (q:=6) (by decide) (by decide)
  have loss := weighted_image_add_ghost_rank b (zeroSpace A 5)
  have ann := finrank_annih (treeSpace A 6)
  rw [Fintype.card_fin] at ann
  change WidthTreeRank A 6+finrank K (annih (treeSpace A 6))=18 at ann
  rw [e6] at ann
  have map := Submodule.finrank_mono (paid_pure_weighted_image (m:=5) (n:=6) ho (by decide))
  change WidthPureRank A 5+1≤WidthPureRank A 6 at h6
  change 11+WidthPureRank A 6+finrank K (back A b 0)≤18 at cap
  change finrank K ((zeroSpace A 5).map (diag b))+WidthGhostRank A b 5=WidthPureRank A 5 at loss
  exact ⟨h5,h6,by omega,e5,e6,by omega⟩

theorem ActualWidthFrame.pure_pairs (R : ActualWidthFrame A b) :
    (WidthPureRank A 5=5 ∧ WidthPureRank A 6=6) ∨
    (WidthPureRank A 5=5 ∧ WidthPureRank A 6=7) ∨
    (WidthPureRank A 5=6 ∧ WidthPureRank A 6=7) := by
  have cap := R.cap
  exact measured_pure_pairs R.five R.grow (by omega)

/-- At actual f₆=7, the initial adjoint vanishes and all four paid
reverse grades fill the true annihilator. For any last *active*
physical position t its clock is one and every literal suffix axis
from t onward is present, with no hypothesis on earlier weights. -/
theorem actual_great_six_terminal [CharZero K]
    (ha : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=7) {t : Fin 18} (term : LastActive b t) :
    firstSeed A b=0 ∧ nodes A t=1 ∧
      MeasuredReverseCapacity A b 6 4 ∧
      (∀ n≤4, finrank K (back A b n)=n) ∧
      (∀ i : Fin 18, t ≤ i → coordinate (K:=K) i ∈ treeSpace A 6) := by
  have F := actual_width_eighteen_frame ha ho
  have e : WidthTreeRank A 6=14 := by rw [F.numerical6,f6]
  have cap : 18≤WidthTreeRank A 6+4 := by rw [e]
  obtain ⟨seed,unit,_,axis⟩ :=
    reverse_capacity_terminal ha ho (j:=6) (n:=4) (by decide) cap term
  have M := reverse_capacity_paid_measured ha ho (j:=6) (n:=4) (by decide)
    (by rw [first_dim_zero seed]; omega)
  refine ⟨seed,unit,M,?_,axis⟩
  intro n hn
  simpa only [first_dim_zero seed,zero_add] using (M.flagExact n hn).2.1

/-- The last live coordinate used by the sharp chart is earned from
ordinary order, not selected arbitrarily among equal labels. -/
theorem exists_actual_great_six_terminal [CharZero K]
    (ha : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=7) :
    ∃ t : Fin 18, LastActive b t ∧ firstSeed A b=0 ∧ nodes A t=1 ∧
      MeasuredReverseCapacity A b 6 4 ∧
      (∀ n≤4, finrank K (back A b n)=n) ∧
      (∀ i : Fin 18, t ≤ i → coordinate (K:=K) i ∈ treeSpace A 6) := by
  obtain ⟨t,term⟩ := exists_lastActive ho (by decide)
  exact ⟨t,term,actual_great_six_terminal ha ho f6 term⟩

#print axioms paid_pure_weighted_image
#print axioms actual_width_eighteen_frame
#print axioms actual_great_six_terminal

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
