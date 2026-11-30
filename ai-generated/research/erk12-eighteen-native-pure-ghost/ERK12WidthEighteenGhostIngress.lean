module
public import ERK12WidthEighteenRanks
public import RKCert.ReviewedNative.ReverseClockGain
public import RKCert.ReviewedNative.ForwardNodalGain
public import RKCert.ReviewedNative.NativeClockStaircase
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Module Reverse Polynomial RKCert.Endpoint
open scoped Matrix

noncomputable section

variable {K : Type*} [Field K]

/-- The genuine origin is part of the separation. A numerical column of
grade q that reads zero at the origin and has q paid ordinary probes
is a true pure column, including at the even cutoff p=2q. -/
theorem origin_paid_probes_pure {s p q : ℕ} {A : Matrix (Fin (s+1)) (Fin (s+1)) K}
    {b : Fin (s+1)→K}
    (ha : ∀ i j,i≤j → A i j=0) (ho : HasOrder p A b) (hqp : q+1≤p) (hp : 2*q≤p)
    {v : Fin (s+1)→K} (hv : v∈treeSpace A q) (h0 : v 0=0)
    (hprobe : ∀ k<q,probe A b k v=0) : v∈zeroSpace A q := by
  rw [treeSpace_coeff_sup ho hqp] at hv
  obtain ⟨_,⟨a,rfl⟩,w,hw,he⟩ := Submodule.mem_sup.mp hv
  have a0 : a 0=0 := by
    have e := congrFun he 0
    have wz : w 0=0 := origin_zeroSpace ha q hw
    rw [Pi.add_apply,coeffEval_origin ha,wz,add_zero,h0] at e
    exact e
  have checks (i : Fin q) :
      (∑ j : Fin q,a j.succ / ((i.val+j.val+2 : ℕ):K))=0 := by
    have d := hprobe i.val i.isLt
    rw [←he,map_add,probe_zeroSpace ho (by have := i.isLt; omega) hw,
      add_zero,probe_coeffEval ho (by have := i.isLt; omega),Fin.sum_univ_succ,
      a0,zero_div,zero_add] at d
    simpa only [Fin.val_succ,Nat.add_assoc] using d
  have z := moments_detect ho (d:=2) (by decide) (by omega)
    (fun i j => by have := i.isLt; have := j.isLt; omega)
    (fun j : Fin q=>a j.succ) checks
  have az : a=0 := funext (Fin.cases a0 z)
  rwa [←he,az,map_zero,zero_add]

/-- Reverse chronological Hermite gain on a full numerical annihilator.
The advanced space is the previous true numerical annihilator, not a pure
reverse flag. All primitive residuals are paid by the original order. -/
theorem full_annihilator_reflected_gain [CharZero K] {s p j r : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}
    (ha : ∀ i k,i≤k → A i k=0) (ho : HasOrder p A b) (hr : 0<r)
    (pay : j+2*r+1≤p)
    (stable : (annih (treeSpace A (j+1))).map (diag (reflectedClock A))≤annih (treeSpace A (j+1))) :
    finrank K (annih (treeSpace A (j+1)))+r≤finrank K (annih (treeSpace A j)) := by
  let U := annih (treeSpace A (j+1))
  let Z := annih (treeSpace A j)
  let c := reflectedClock A
  have masks : MaskInvariant c U :=
    clock_mask_invariant (fun _ hv=>stable (Submodule.mem_map_of_mem hv))
  have mass (v : Fin s→K) (hv : v∈U) : ∑ i,v i=0 := by
    have h := mem_annih.mp hv _ (one_mem_treeSpace A (j+1))
    simpa only [row_apply,dotProduct,Pi.one_apply,mul_one] using h
  have enough := reverse_failed_clock_blocks ho U masks mass (r:=r) (by omega)
  refine ordered_hermite_outgoing Fin.revPerm _ (causal_transpose ha) c b U Z masks
    (annih_antitone (treeSpace_mono A (Nat.le_succ j))) ?_ r enough ?_
  · intro v hv
    exact annih_map_transpose (mat_treeSpace A j) (Submodule.mem_map_of_mem hv)
  · intro P hp
    have h := reverse_primitive_next (A:=A) (b:=b) (2*r-2) P (by omega)
    exact primitiveBack_annih ho j _ (by omega) h

variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

theorem axis_in_ghostSpace {g : Fin 18} (ghost : b g=0) :
    coordinate (K:=K) g∈ghostSpace b := by
  apply mem_ghostSpace.mpr
  intro i
  by_cases eq : i=g
  · simp [eq,ghost]
  · simp [coordinate,eq]

/-- A paid axis at a nonorigin ghost has zero scalar model. This is a
physical coordinate result; c(g) may equal another clock, including zero. -/
theorem actual_paid_ghost_axis_pure (ha : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    {g : Fin 18} (notOrigin : g≠0) (ghost : b g=0)
    (paid : coordinate (K:=K) g∈treeSpace A 6) :
    coordinate (K:=K) g∈zeroSpace A 6 := by
  refine origin_paid_probes_pure ha ho (q:=6) (by decide) (by decide)
    paid (by simp [coordinate,Pi.single_apply,notOrigin]) ?_
  intro k _
  simp only [probe,row_coordinate,ghost,zero_mul]

/-- The lower forward member must likewise escape on a one-rank step. -/
theorem actual_flat_five_clock_escape [CharZero K] (ha : ∀ i j,i≤j → A i j=0)
    (ho : HasOrder 12 A b) (h : WidthPureRank A 6≤WidthPureRank A 5+1) :
    ¬ (zeroSpace A 5).map (diag (nodes A))≤zeroSpace A 5 := by
  intro inv
  have sep : PolySeparated A 5 := PolySeparated.of_coeff (explicit_coeff_separated ha ho (by decide))
  have d := clock_invariant_outgoing ha sep le_rfl inv
  change WidthPureRank A 5+3≤WidthPureRank A 6 at d
  omega

/-- The upper pure member also escapes on a one-rank step. The native
incoming Hermite debit uses the origin-paid grade-six separation. -/
theorem actual_flat_six_clock_escape [CharZero K] (ha : ∀ i j,i≤j → A i j=0)
    (ho : HasOrder 12 A b) (h : WidthPureRank A 6≤WidthPureRank A 5+1) :
    ¬ (zeroSpace A 6).map (diag (nodes A))≤zeroSpace A 6 := by
  intro inv
  have sep : PolySeparated A 6 := PolySeparated.of_coeff (explicit_coeff_separated ha ho (by decide))
  have d := clock_invariant_incoming (j:=5) ha sep inv
  change WidthPureRank A 5+3≤WidthPureRank A 6 at d
  omega

/-- Genuine grade-five pure ghost ingress. A zero weight at any nonorigin
physical row forces a nonzero vector in the weighted kernel of F₅.
The proof is characteristic-zero, with no weight signs or clock labels
assumed. This excludes only the zero-kernel alternative. -/
theorem actual_internal_ghost_intersection [CharZero K]
    (ha : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    {g : Fin 18} (notOrigin : g≠0) (ghost : b g=0) :
    (zeroSpace A 5 ⊓ ghostSpace b : Submodule K (Fin 18→K))≠⊥ := by
  let F := zeroSpace A 5
  let S := zeroSpace A 6
  let C := diag (nodes A)
  let B := diag b
  let t := coordinate (K:=K) g
  let W := annih (treeSpace A 6)
  intro noGhost
  have M := actual_width_eighteen_frame ha ho
  have dim0 : WidthGhostRank A b 5=0 := by rw [WidthGhostRank,noGhost,finrank_bot]
  have budget := M.ghost
  rw [dim0,Nat.add_zero] at budget
  obtain ⟨F5,F6⟩ := no_weighted_kernel_sizes M.five M.grow budget
  have e6 : WidthTreeRank A 6=13 := by rw [M.numerical6,F6]
  have w5 : finrank K W=5 := by
    have d := finrank_annih (treeSpace A 6)
    rw [Fintype.card_fin] at d
    change WidthTreeRank A 6+finrank K W=18 at d
    rw [e6] at d
    change 13+finrank K W=18 at d
    omega
  have led := weighted_image_add_ghost_rank b F
  change finrank K (F.map B)+WidthGhostRank A b 5=WidthPureRank A 5 at led
  rw [dim0,Nat.add_zero,F5] at led
  have W_eq : F.map B=W := Submodule.eq_of_le_of_finrank_le
    (paid_pure_weighted_image (m:=5) (n:=6) ho (by decide)) (by omega)
  have inG : t∈ghostSpace b := axis_in_ghostSpace ghost
  have notF : t∉F := by
    intro ht
    have h : t∈zeroSpace A 5 ⊓ ghostSpace b := Submodule.mem_inf.mpr ⟨ht,inG⟩
    rw [noGhost,Submodule.mem_bot] at h
    have ee := congrFun h g
    simp [t,coordinate] at ee
  have axis : t∈treeSpace A 6 := by
    apply coordinate_mem_of_annih_zero _ g
    intro w hw
    change w∈W at hw
    rw [←W_eq] at hw
    obtain ⟨u,_,rfl⟩ := hw
    simp only [B,diag_apply,ghost,zero_mul]
  have vt : t∈S := actual_paid_ghost_axis_pure ha ho notOrigin ghost axis
  have into : F≤S := zeroSpace_mono A (by decide)
  have satS : S=F ⊔ K∙t := by
    have dim := Submodule.finrank_sup_span_singleton (v:=t) notF
    change finrank K (F ⊔ K∙t : Submodule K (Fin 18→K))=WidthPureRank A 5+1 at dim
    exact (Submodule.eq_of_le_of_finrank_le
      (sup_le into ((Submodule.span_singleton_le_iff_mem ..).mpr vt))
      (by change WidthPureRank A 6≤_; omega)).symm
  have flat : WidthPureRank A 6≤WidthPureRank A 5+1 := by omega
  have cEdge : ¬F.map C≤F := actual_flat_five_clock_escape ha ho flat
  have stepS : S=F ⊔ F.map C :=
    zeroSpace_clock_step_of_unit (A:=A) (n:=5) flat cEdge
  have ct : C t=nodes A g • t := by
    ext i
    by_cases e : i=g
    · subst i; simp [C,diag_apply,Pi.smul_apply,smul_eq_mul]
    · simp [C,t,coordinate,Ne.symm e,diag_apply]
  have stabS : S.map C≤S := by
    rw [satS]
    rintro v ⟨u,hu,rfl⟩
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [map_add,map_smul,ct]
    apply (F ⊔ K∙t).add_mem
    · rw [←satS,stepS]
      exact (show F.map C≤F ⊔ F.map C from le_sup_right) (Submodule.mem_map_of_mem hx)
    · exact (show K∙t≤F ⊔ K∙t from le_sup_right)
        ((K∙t).smul_mem _ ((K∙t).smul_mem _ (Submodule.mem_span_singleton_self _)))
  exact actual_flat_six_clock_escape ha ho flat stabS

#print axioms origin_paid_probes_pure
#print axioms full_annihilator_reflected_gain
#print axioms actual_flat_six_clock_escape
#print axioms actual_internal_ghost_intersection

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
