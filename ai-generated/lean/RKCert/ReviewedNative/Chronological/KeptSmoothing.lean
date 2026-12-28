module
public import RKCert.ReviewedNative.Chronological.ScaleArithmetic

@[expose] public section
namespace RKResearch.Certified.Graded.Chronological
open Module
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {n m : ℕ}

/-- The common-mesh estimate with arbitrary retained grades. The
histogram still includes every mark from every grade, while the mesh
step bound is imposed only at retained grades. -/
theorem smoothing_kept_mesh_average {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {g : ℕ} (r : Fin m→ℕ) (step : Fin m→Fin g) (isD : Fin m→Bool)
    (J : Finset (Fin g)) (d L : Fin g→ℕ) (N Lmax R : ℕ)
    (hN : ∀ j,d j*L j=N) (hL : ∀ j∈J,L j≤Lmax)
    (hn : 0 < N) (η S : F) (hη : 0<η) (hS : 0<S) :
    (∑ j∈J,(∑ i : Fin (d j),
      ((min (stepBroadLeft r step isD j 0 ((i.val+1)*L j))
        (stepBroadRight r step isD j 0 ((i.val+1)*L j)):ℕ):F)/
      (η*S+((min (outerLeftMarks r R ((i.val+1)*L j)).card
        (outerRightMarks r R ((i.val+1)*L j)).card : ℕ):F)))/(d j:F))≤
      1+((2*(R+Lmax)+1:ℕ):F)*(m:F)/(η*S*(N:F)) := by
  let f (j : Fin g) (i : Fin (d j)) : F :=
      ((min (stepBroadLeft r step isD j 0 ((i.val+1)*L j))
        (stepBroadRight r step isD j 0 ((i.val+1)*L j)):ℕ):F)/
      (η*S+((min (outerLeftMarks r R ((i.val+1)*L j)).card
        (outerRightMarks r R ((i.val+1)*L j)).card : ℕ):F))
  let z (j : Fin g) (x : Fin N) : F :=
      ((min (stepBroadLeft r step isD j Lmax x.val)
        (stepBroadRight r step isD j Lmax x.val):ℕ):F)/
      (η*S+((min (outerLeftMarks r (R+Lmax) x.val).card
        (outerRightMarks r (R+Lmax) x.val).card : ℕ):F))
  have he (j : Fin g) (hj : j∈J) : (L j:F)*(∑ i,f j i)≤∑ x,z j x := by
    rw [mesh_replicate_sum (d j) (L j) N (hN j)]
    apply Finset.sum_le_sum
    intro x _
    have hr := mesh_point_range (d j) (L j) N (hN j) x
    exact smoothing_sample_to_grid r step isD j x.val _ Lmax R hr.1
      (hr.2.trans (Nat.add_le_add_left (hL j hj) x.val)) η S hη hS
  have hs := Finset.sum_le_sum (fun j hj=>he j hj)
  rw [Finset.sum_comm] at hs
  have hz (j : Fin g) (x : Fin N) : 0≤z j x :=
    div_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg hη.le hS.le) (Nat.cast_nonneg _))
  have hsub : (∑ x : Fin N,∑ j∈J,z j x)≤∑ x : Fin N,∑ j : Fin g,z j x := by
    apply Finset.sum_le_sum
    intro x _
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) (fun j _ _=>hz j x)
  have hc := (hs.trans hsub).trans (smoothing_step_grid_sum r step isD Lmax (R+Lmax) N (by omega) η S hη hS)
  have hpos : 0 < (N:F) := Nat.cast_pos.mpr hn
  have hd (j : Fin g) : 0 < (d j:F) := by
    apply Nat.cast_pos.mpr
    by_contra hz
    have : d j=0 := by omega
    have hhj := hN j
    rw [this,zero_mul] at hhj
    exact (Nat.ne_of_gt hn) hhj.symm
  have he' (j : Fin g) : (L j:F)*(∑ i,f j i)/(N:F)=(∑ i,f j i)/(d j:F) := by
    apply (eq_div_iff (ne_of_gt (hd j))).mpr
    have hcast : (d j:F)*(L j:F)=(N:F) := by exact_mod_cast hN j
    calc
      _ = ((d j:F)*(L j:F)*(∑ i,f j i))/(N:F) := by ring
      _ = ∑ i,f j i := by rw [hcast,mul_comm (N:F),mul_div_cancel_right₀ _ hpos.ne']
  have hh := div_le_div_of_nonneg_right hc hpos.le
  rw [add_div,div_self hpos.ne',div_div] at hh
  have hsum : (∑ j∈J,(L j:F)*(∑ i,f j i))/(N:F)=∑ j∈J,(∑ i,f j i)/(d j:F) := by
    simp only [div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    simpa only [div_eq_mul_inv,Finset.sum_mul] using he' j
  rw [hsum] at hh
  exact hh

/-- All actual marks contribute to the denominator even when some
grades are dropped from the final sum. -/
theorem paidWord_kept_mark_smoothing {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {p : ℕ} {A : Matrix (Fin n) (Fin n) K} {b : Fin n→K}
    (h : RKResearch.Certified.Graded.HasACWordOrder p A b) (g q : ℕ)
    (hp : g+q<p) (J : Finset (Fin q)) (L : Fin q→ℕ) (N Lmax R : ℕ)
    (hN : ∀ j,(activePositions (paidWordDefect A b p (g+j.val)) (acWordSpace A (g+j.val))).card*L j=N)
    (hL : ∀ j∈J,L j≤Lmax) (hn : 0 < N) (η S : F) (hη : 0<η) (hS : 0<S) :
    let D := paidWordDefect A b p
    let V := acWordSpace A
    let r := markMeshRank D V g q L
    let d := fun j : Fin q=>(activePositions (D (g+j.val)) (V (g+j.val))).card
    let x := fun j : Fin q=>fun i : Fin n=>prefixActive (activePositions (D (g+j.val)) (V (g+j.val))) (i.val+1)*L j
    (∑ j∈J,(∑ i∈activePositions (D (g+j.val)) (V (g+j.val)),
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
  have hs := smoothing_kept_mesh_average r step isD J d L N Lmax R hN hL hn η S hη hS
  change (∑ j∈J,(∑ i∈activePositions (D (g+j.val)) (V (g+j.val)),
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

end
end RKResearch.Certified.Graded.Chronological
