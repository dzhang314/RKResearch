module

public import RKCert.TreeMoments
public import RKCert.NearOrder.ExactSpineScalar

@[expose] public section

namespace RKCert.NearOrder
open RKCert.Paired
open scoped BigOperators

/-- Product (a+1)...(a+n), including the empty product. This avoids all
factorial division in the coefficient ring. -/
def rise (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => rise a n * (a+n+1)

theorem factorial_mul_rise (a n : ℕ) :
    a.factorial * rise a n = (a+n).factorial := by
  induction n with
  | zero => simp [rise]
  | succ n ih =>
    rw [rise, ← mul_assoc, ih]
    rw [show a+(n+1)=a+n+1 by omega, Nat.factorial_succ]
    ac_rfl

theorem rise_succ_start (a n : ℕ) :
    rise a (n+1) = (a+1) * rise (a+1) n := by
  induction n with
  | zero => simp [rise]
  | succ n ih =>
    rw [rise, ih, rise]
    ring

/-- Successive unary extensions. -/
def extendSpine : ℕ → Tree → Tree
  | 0, t => t
  | n+1, t => .attach (extendSpine n t) .leaf

@[simp] theorem order_extendSpine (r : ℕ) (t : Tree) :
    (extendSpine r t).order = t.order+r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [extendSpine, Tree.order, ih, Nat.add_assoc]

theorem density_extension (t : Tree) :
    (Tree.attach t .leaf).density = (t.order+1)*t.density := by
  simp [Tree.density, Tree.order, Tree.childDensityProduct]

theorem density_extendSpine (r : ℕ) (t : Tree) :
    (extendSpine r t).density = t.density * rise t.order r := by
  induction r with
  | zero => simp [extendSpine, rise]
  | succ r ih =>
    rw [extendSpine, density_extension, order_extendSpine, ih, rise]
    ac_rfl

theorem childDensity_chain (k : ℕ) :
    (Tree.chain k).childDensityProduct = k.factorial := by
  cases k with
  | zero => rfl
  | succ k =>
    change (Tree.chain k).order * (Tree.chain k).childDensityProduct * 1 =
      (k+1).factorial
    rw [mul_one, ← Tree.density, Tree.density_chain]

/-- Tree whose stage column is A^r C^j A^k 1. -/
def spineTree (r j k : ℕ) : Tree :=
  extendSpine r (Tree.addLeaves j (Tree.chain k))

@[simp] theorem order_spineTree (r j k : ℕ) :
    (spineTree r j k).order = k+j+r+1 := by
  simp [spineTree]; omega

theorem density_spineTree (r j k : ℕ) :
    (spineTree r j k).density = k.factorial * rise (k+j) (r+1) := by
  rw [spineTree, density_extendSpine, Tree.density_addLeaves,
    childDensity_chain, Tree.order_addLeaves, Tree.order_chain, rise_succ_start]
  rw [show j+(k+1)=k+j+1 by omega]
  ac_rfl

/-- The integer p! divided by the tree factorial, represented without division. -/
def spineIdeal (p r j k : ℕ) : ℕ :=
  rise k j * rise (k+j+r+1) (p-(k+j+r+1))

theorem density_mul_spineIdeal {p r j k : ℕ} (hn : k+j+r+1 ≤ p) :
    (spineTree r j k).density * spineIdeal p r j k = p.factorial := by
  calc
    _ = (k.factorial * rise k j) * rise (k+j) (r+1) *
          rise (k+j+r+1) (p-(k+j+r+1)) := by
          rw [density_spineTree, spineIdeal]; ac_rfl
    _ = (k+j).factorial * rise (k+j) (r+1) *
          rise (k+j+r+1) (p-(k+j+r+1)) := by rw [factorial_mul_rise]
    _ = (k+j+r+1).factorial * rise (k+j+r+1) (p-(k+j+r+1)) := by
          rw [factorial_mul_rise, show k+j+(r+1)=k+j+r+1 by omega]
    _ = p.factorial := by rw [factorial_mul_rise, Nat.add_sub_of_le hn]

section Algebra
variable {R : Type*} [CommSemiring R] {s : ℕ}

theorem stageWeight_chain_lin (A : Fin s → Fin s → R) (k : ℕ) :
    stageWeight A (Tree.chain k) = ((mat A : Module.End R (Vec R s))^k) 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext i
    rw [stageWeight_chain_succ, pow_succ', Module.End.mul_eq_comp,
      LinearMap.comp_apply, ← ih, mat_apply]

theorem stageWeight_extendSpine (A : Fin s → Fin s → R) (r : ℕ) (t : Tree) :
    stageWeight A (extendSpine r t) =
      ((mat A : Module.End R (Vec R s))^r) (stageWeight A t) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    ext i
    rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, ← ih]
    simp [extendSpine, stageWeight, mat_apply]

theorem stageWeight_spineTree (A : Fin s → Fin s → R) (r j k : ℕ) :
    stageWeight A (spineTree r j k) =
      ((mat A : Module.End R (Vec R s))^r)
        (diag (fun i => nodes A i ^ j) (((mat A : Module.End R (Vec R s))^k) 1)) := by
  rw [spineTree, stageWeight_extendSpine]
  congr 1
  ext i
  rw [stageWeight_addLeaves, diag_apply, stageWeight_chain_lin]

/-- Only the linear-sized top four grades with at most three extra leaves. -/
def HasTopSpineOrder (A : Fin s → Fin s → R) (b : Vec R s) (p : ℕ) : Prop :=
  ∀ r j k : ℕ, j ≤ 3 → p-3 ≤ k+j+r+1 → k+j+r+1 ≤ p →
    ((spineTree r j k).density : R) * weight A b (spineTree r j k) = 1

theorem topSpine_of_treeOrder {A : Fin s → Fin s → R} {b : Vec R s} {p : ℕ}
    (h : HasTreeOrderAtLeast A b p) : HasTopSpineOrder A b p := by
  intro r j k _ _ hgrade
  exact h _ (by simpa only [order_spineTree] using hgrade)

def spineMoment (A : Fin s → Fin s → R) (b : Vec R s) (p r j k : ℕ) : R :=
  (p.factorial : R) * row b
    (((mat A : Module.End R (Vec R s))^r)
      (diag (fun i => nodes A i ^ j) (((mat A : Module.End R (Vec R s))^k) 1)))

theorem spineMoment_target_of_condition {A : Fin s → Fin s → R} {b : Vec R s} {p : ℕ}
    (r j k : ℕ) (hr : k+j+r+1 ≤ p)
    (hcond : ((spineTree r j k).density : R) * weight A b (spineTree r j k) = 1) :
    spineMoment A b p r j k = (spineIdeal p r j k : R) := by
  have hd : (((spineTree r j k).density : ℕ) : R) * (spineIdeal p r j k : R) =
      (p.factorial : R) := by
    simpa only [Nat.cast_mul] using congrArg (fun n : ℕ => (n : R))
      (density_mul_spineIdeal hr)
  rw [spineMoment, ← stageWeight_spineTree, ← hd]
  change ((spineTree r j k).density : R) * (spineIdeal p r j k : R) *
      weight A b (spineTree r j k) = _
  calc
    _ = (spineIdeal p r j k : R) *
          (((spineTree r j k).density : R) * weight A b (spineTree r j k)) := by ac_rfl
    _ = _ := by rw [hcond, mul_one]

/-- The previous top-spine interface is the single-condition normalization
applied to one member of the paid family. -/
theorem spineMoment_target {A : Fin s → Fin s → R} {b : Vec R s} {p : ℕ}
    (h : HasTopSpineOrder A b p) (r j k : ℕ) (hj : j ≤ 3)
    (hl : p-3 ≤ k+j+r+1) (hr : k+j+r+1 ≤ p) :
    spineMoment A b p r j k = (spineIdeal p r j k : R) :=
  spineMoment_target_of_condition r j k hr (h r j k hj hl hr)

end Algebra
end RKCert.NearOrder
