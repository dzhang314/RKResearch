module

public import RKCert.NearOrder.Support
public import RKCert.NearOrder.ExactSpineTree

@[expose] public section

/-! Narrow exact windows of the tall spine moments. The support identity is
independent of order conditions and remains true when any path factor vanishes. -/

namespace RKCert.NearOrder
open RKCert.Paired
open Module
open scoped BigOperators

section Effective
variable {R : Type*} [CommSemiring R] {s : ℕ}

abbrev transposeLin (A : Fin s → Fin s → R) := mat (fun i j => A j i)

theorem row_flip_transpose (A : Fin s → Fin s → R) (w v : Vec R s) :
    row (transposeLin A w) v = row w (mat A v) := by
  simp only [row_apply, mat_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ac_rfl

theorem row_flip_transpose_pow (A : Fin s → Fin s → R) (w v : Vec R s) (n : ℕ) :
    row (((transposeLin A : Module.End R (Vec R s))^n) w) v =
      row w (((mat A : Module.End R (Vec R s))^n) v) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    calc
      _ = row (((transposeLin A : Module.End R (Vec R s))^n) w) (mat A v) := by
        rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, row_flip_transpose]
      _ = row w (((mat A : Module.End R (Vec R s))^n) (mat A v)) := ih _
      _ = _ := by rw [pow_succ, Module.End.mul_eq_comp, LinearMap.comp_apply]

theorem transpose_pow_zero_at_late {A : Fin s → Fin s → R} (ha : StrictLower A)
    (w : Vec R s) (n : ℕ) (i : Fin s) (hi : s ≤ i.val+n) :
    (((transposeLin A : Module.End R (Vec R s))^n) w) i = 0 := by
  induction n generalizing i with
  | zero => have := i.isLt; omega
  | succ n ih =>
    rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, mat_apply]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j.val ≤ i.val
    · rw [ha j i hj, zero_mul]
    · rw [ih j (by omega), mul_zero]

/-- Effective row through physical stage m (using one-based m). -/
def tallRow (A : Fin s → Fin s → R) (b : Vec R s) (p m : ℕ) : Vec R s :=
  (p.factorial : R) • (((transposeLin A : Module.End R (Vec R s))^(p-m)) b)

theorem tallRow_pair (A : Fin s → Fin s → R) (b v : Vec R s) (p m : ℕ) :
    row (tallRow A b p m) v =
      (p.factorial : R) * row b (((mat A : Module.End R (Vec R s))^(p-m)) v) := by
  rw [tallRow]
  have hs :
      row ((p.factorial : R) •
        (((transposeLin A : Module.End R (Vec R s))^(p-m)) b)) v =
      (p.factorial : R) * row
        (((transposeLin A : Module.End R (Vec R s))^(p-m)) b) v := by
    simp only [row_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
  rw [hs, row_flip_transpose_pow]

theorem tallRow_through {A : Fin s → Fin s → R} (ha : StrictLower A)
    (b : Vec R s) (m : ℕ) (hm : 1 ≤ m) (hms : m ≤ s) :
    RowThrough (tallRow A b s m) (m-1) := by
  intro i hi
  have hz := transpose_pow_zero_at_late ha b (s-m) i (by omega)
  simp [tallRow, hz]

theorem matPow_comp (A : Fin s → Fin s → R) (r k : ℕ) (v : Vec R s) :
    (((mat A : Module.End R (Vec R s))^r)
      (((mat A : Module.End R (Vec R s))^k) v)) =
    (((mat A : Module.End R (Vec R s))^(r+k)) v) := by
  rw [pow_add, Module.End.mul_eq_comp, LinearMap.comp_apply]

theorem tallRow_spine (A : Fin s → Fin s → R) (b : Vec R s) (p m r j k : ℕ) :
    row (tallRow A b p m)
      (((mat A : Module.End R (Vec R s))^r)
        (diag (fun i => nodes A i ^ j) (((mat A : Module.End R (Vec R s))^k) 1))) =
      spineMoment A b p (p-m+r) j k := by
  rw [tallRow_pair, matPow_comp, spineMoment]

theorem diag_power_zero (c v : Vec R s) :
    diag (fun i => c i ^ (0:ℕ)) v = v := by
  ext i
  simp only [diag_apply, pow_zero, one_mul]

theorem diag_power_one (c v : Vec R s) :
    diag (fun i => c i ^ (1:ℕ)) v = diag c v := by
  ext i
  simp only [diag_apply, pow_one]

theorem localPair_factor {A : Fin s → Fin s → R} (ha : StrictLower A)
    {u v : Vec R s} {i j : Fin s}
    (hu : RowThrough u i.val) (hv : ColumnFrom v j.val)
    (hji : j.val ≤ i.val) :
    row u (((mat A : Module.End R (Vec R s))^(i.val-j.val)) v) =
      u i * path A j.val (i.val-j.val) * v j := by
  have h := pathPair_factor (u:=fun _ => u) (v:=fun _ => v)
    (i:=i) (j:=j) ha hu hv hji
  simpa only [pathPair] using h

/-- Rank-one adjacent-path identity for supported inputs and outputs. -/
theorem localWindow_minor {A : Fin s → Fin s → R} (ha : StrictLower A)
    {u u' v v' : Vec R s} {i k j : Fin s}
    (hu : RowThrough u i.val) (hu' : RowThrough u' k.val)
    (hv : ColumnFrom v j.val) (hv' : ColumnFrom v' k.val)
    (hjk : j.val ≤ k.val) (hki : k.val ≤ i.val) :
    row u (((mat A : Module.End R (Vec R s))^(i.val-j.val)) v) * row u' v' =
      row u (((mat A : Module.End R (Vec R s))^(i.val-k.val)) v') *
      row u' (((mat A : Module.End R (Vec R s))^(k.val-j.val)) v) := by
  rw [localPair_factor ha hu hv (hjk.trans hki),
    row_at_single hu' hv', localPair_factor ha hu hv' hki,
    localPair_factor ha hu' hv hjk]
  have hdiff : i.val-j.val = (k.val-j.val)+(i.val-k.val) := by omega
  have hstart : j.val+(k.val-j.val)=k.val := by omega
  rw [hdiff, path_add, hstart]
  ac_rfl
end Effective

section Clock
variable {R : Type*} [CommRing R] {s : ℕ}

def clockCut (c : Vec R s) (a : R) : Module.End R (Vec R s) :=
  diag (fun i => c i-a)

theorem row_clockCut (c : Vec R s) (a : R) (u v : Vec R s) :
    row (clockCut c a u) v = row u (clockCut c a v) := by
  simp only [clockCut, row_apply, diag_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem clockCut_input {c v : Vec R s} {j : Fin s}
    (hv : ColumnFrom v j.val) :
    ColumnFrom (clockCut c (c j) v) (j.val+1) := by
  intro i hi
  by_cases h : i.val < j.val
  · simp [clockCut, hv i h]
  · have he : i=j := Fin.ext (by omega)
    subst i
    simp [clockCut]

theorem clockCut_output {c v : Vec R s} {j : Fin s}
    (hj : 1 ≤ j.val) (hv : RowThrough v j.val) :
    RowThrough (clockCut c (c j) v) (j.val-1) := by
  intro i hi
  by_cases h : j.val < i.val
  · simp [clockCut, hv i h]
  · have he : i=j := Fin.ext (by omega)
    subst i
    simp [clockCut]

theorem clockCut_one_expand (c v : Vec R s) (a : R) :
    clockCut c a v = diag c v-a • v := by
  ext i
  simp only [clockCut, diag_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem clockCut_two_expand (c v : Vec R s) (a d : R) :
    clockCut c d (clockCut c a v) =
      diag (fun i => c i^2) v-(a+d) • diag c v+(a*d) • v := by
  ext i
  simp only [clockCut, diag_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem clockCut_three_expand (c v : Vec R s) (a b d : R) :
    clockCut c d (clockCut c b (clockCut c a v)) =
      diag (fun i => c i^3) v-(a+b+d) • diag (fun i => c i^2) v+
      (a*b+a*d+b*d) • diag c v-(a*b*d) • v := by
  ext i
  simp only [clockCut, diag_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem gapTwoWindow {A : Fin s → Fin s → R} (ha : StrictLower A)
    (c e β : Vec R s) (j : Fin s) (hd : j.val+2 < s)
    (he : ColumnFrom e j.val) (hβ : RowThrough β (j.val+2)) :
    row β (((mat A : Module.End R (Vec R s))^2) e) *
        row β (clockCut c (c ⟨j.val+2,hd⟩) (clockCut c (c j) e)) =
    row β (mat A (clockCut c (c j) e)) *
        row β (clockCut c (c ⟨j.val+2,hd⟩) (mat A e)) := by
  let k : Fin s := ⟨j.val+1, by omega⟩
  let d : Fin s := ⟨j.val+2, hd⟩
  have he' : ColumnFrom (clockCut c (c j) e) k.val :=
    clockCut_input he
  have hdpos : 1 ≤ d.val := by dsimp [d] <;> omega
  have hβ' : RowThrough (clockCut c (c d) β) k.val := by
    have h := clockCut_output (c:=c) (j:=d) hdpos hβ
    have heq : d.val-1=k.val := by dsimp [d,k] <;> omega
    rw [←heq]
    exact h
  have hwin := localWindow_minor (i:=d) (k:=k) (j:=j) ha hβ hβ' he he'
    (by dsimp [k] <;> omega) (by dsimp [k,d] <;> omega)
  rw [show d.val-j.val=2 by dsimp [d] <;> omega,
    show d.val-k.val=1 by dsimp [d,k] <;> omega,
    show k.val-j.val=1 by dsimp [k] <;> omega, pow_one, row_clockCut, row_clockCut] at hwin
  exact hwin

theorem gapThreeWindow {A : Fin s → Fin s → R} (ha : StrictLower A)
    (c e β : Vec R s) (j : Fin s) (hd : j.val+3 < s)
    (he : ColumnFrom e j.val) (hβ : RowThrough β (j.val+3)) :
    row β (((mat A : Module.End R (Vec R s))^3) e) *
        row β (clockCut c (c ⟨j.val+3,hd⟩)
          (clockCut c (c ⟨j.val+1,by omega⟩) (clockCut c (c j) e))) =
    row β (mat A (clockCut c (c ⟨j.val+1,by omega⟩) (clockCut c (c j) e))) *
        row β (clockCut c (c ⟨j.val+3,hd⟩)
          (((mat A : Module.End R (Vec R s))^2) e)) := by
  let j' : Fin s := ⟨j.val+1, by omega⟩
  let k : Fin s := ⟨j.val+2, by omega⟩
  let d : Fin s := ⟨j.val+3, hd⟩
  have he₁ : ColumnFrom (clockCut c (c j) e) j'.val :=
    clockCut_input he
  have he' : ColumnFrom (clockCut c (c j') (clockCut c (c j) e)) k.val := by
    have h := clockCut_input (c:=c) (j:=j') he₁
    simpa [j',k,Nat.add_assoc] using h
  have hdpos : 1 ≤ d.val := by dsimp [d] <;> omega
  have hβ' : RowThrough (clockCut c (c d) β) k.val := by
    have h := clockCut_output (c:=c) (j:=d) hdpos hβ
    have heq : d.val-1=k.val := by dsimp [d,k] <;> omega
    rw [←heq]
    exact h
  have hwin := localWindow_minor (i:=d) (k:=k) (j:=j) ha hβ hβ' he he'
    (by dsimp [k] <;> omega) (by dsimp [k,d] <;> omega)
  rw [show d.val-j.val=3 by dsimp [d] <;> omega,
    show d.val-k.val=1 by dsimp [d,k] <;> omega,
    show k.val-j.val=2 by dsimp [k] <;> omega, pow_one, row_clockCut, row_clockCut] at hwin
  exact hwin
end Clock

section Moments
variable {R : Type*} [CommRing R] {s : ℕ}

def riseScalar (a : R) : ℕ → R
  | 0 => 1
  | n+1 => riseScalar a n * (a+(n:R)+1)

def fallScalar (a : R) : ℕ → R
  | 0 => 1
  | n+1 => fallScalar a n * (a-(n:R))

theorem cast_rise (a n : ℕ) : (rise a n : R) = riseScalar (a : R) n := by
  induction n with
  | zero => simp [rise, riseScalar]
  | succ n ih =>
    rw [rise, riseScalar, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one, ih]

theorem cast_rise_deficit (p q : ℕ) (hq : q ≤ p) :
    (rise (p-q) q : R) = fallScalar (p : R) q := by
  induction q with
  | zero => simp [rise, fallScalar]
  | succ q ih =>
    rw [rise_succ_start, show p-(q+1)+1=p-q by omega, Nat.cast_mul,
      ih (by omega), Nat.cast_sub (by omega : q ≤ p), fallScalar]
    ring

theorem spineMoment_targetDeficit_of_condition {A : Fin s → Fin s → R} {b : Vec R s} {p : ℕ}
    (r j k q : ℕ) (hgrade : k+j+r+1+q=p)
    (hcond : ((spineTree r j k).density : R) * weight A b (spineTree r j k) = 1) :
    spineMoment A b p r j k =
      riseScalar (k : R) j * fallScalar (p : R) q := by
  rw [spineMoment_target_of_condition r j k (by omega) hcond]
  unfold spineIdeal
  rw [show k+j+r+1=p-q by omega, show p-(p-q)=q by omega,
    Nat.cast_mul, cast_rise, cast_rise_deficit p q (by omega)]


theorem spineMoment_targetDeficit {A : Fin s → Fin s → R} {b : Vec R s} {p : ℕ}
    (h : HasTopSpineOrder A b p) (r j k q : ℕ)
    (hj : j ≤ 3) (hq : q ≤ 3) (hgrade : k+j+r+1+q=p) :
    spineMoment A b p r j k =
      riseScalar (k : R) j * fallScalar (p : R) q :=
  spineMoment_targetDeficit_of_condition r j k q hgrade (h r j k hj (by omega) (by omega))

/-- Effective moments depend only on the original chain length, the number
of root leaves, and the remaining deficit from top grade. -/
theorem tallMoment_target {A : Fin s → Fin s → R} {b : Vec R s} {p : ℕ}
    (h : HasTopSpineOrder A b p) (m r j k q : ℕ)
    (hm : m ≤ p) (hj : j ≤ 3) (hq : q ≤ 3) (hgrade : k+j+r+1+q=m) :
    row (tallRow A b p m)
      (((mat A : Module.End R (Vec R s))^r)
        (diag (fun i => nodes A i ^ j) (((mat A : Module.End R (Vec R s))^k) 1))) =
      riseScalar (k : R) j * fallScalar (p : R) q := by
  rw [tallRow_spine]
  exact spineMoment_targetDeficit h (p-m+r) j k q hj hq (by omega)
end Moments

end RKCert.NearOrder
