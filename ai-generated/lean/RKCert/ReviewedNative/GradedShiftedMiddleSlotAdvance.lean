module

public import RKCert.ReviewedNative.GradedShiftedWordProbes
public import RKCert.ReviewedNative.GradedShiftedWordPrograms

@[expose] public section
namespace RKResearch.Certified.Graded.ShiftedProbes
open ShiftedWords GradedPathHeight GradedPathHeight.Words
open scoped Matrix
variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K] {A : Matrix I I K} {b : I→K} {g : K}

/-- A centered mark may replace a strict hop precisely where all active
rows of that cover level have its clock. We only use this predicate as
a sufficient, paid advance test. -/
def Allowed {H : ℕ} (D : Profile (edgeMatrix A g) b H) (k : ℕ) : Letter K→Prop
  | .hop r=>r=g
  | .mark c=>∀i,D.active i → D.level i=k → nodes A i=c

theorem next_col {H k : ℕ} {D : Profile (edgeMatrix A g) b H} {x : I→K}
    (hx : D.Col k x) {p : Letter K} (allow : Allowed D k p) : D.Col (k+1) (act A p x) := by
  cases p with
  | hop r=>
    change r=g at allow
    subst r
    rw [act_hop]
    exact D.col_power hx 1
  | mark r=>
    rw [act_mark]
    exact D.mark_col hx (fun i ai li=>sub_eq_zero.mpr (allow i ai li))

theorem three_slot_zero {H k : ℕ} (D : Profile (edgeMatrix A g) b H) {x y : I→K}
    (hx : D.Col k x) (hy : D.Row (k+2) y) {p q r : Letter K}
    (hp : Allowed D k p) (hq : Allowed D (k+1) q) (hr : Allowed D (k+2) r) :
    y ⬝ᵥ run A [p,q,r] x=0 := by
  have out:=next_col (next_col (next_col hx hp) hq) hr
  apply Finset.sum_eq_zero
  intro i _
  change y i*(act A r (act A q (act A p x))) i=0
  by_cases z : y i=0
  · rw [z,zero_mul]
  · obtain ⟨ai,up⟩:=hy i z
    have zero : act A r (act A q (act A p x)) i=0:=by by_contra nz;have := out i ai nz;omega
    rw [zero,mul_zero]

omit [DecidableEq I] in
theorem read_append_run (A : Matrix I I K) (b : I→K) (w u : List (Letter K)) (x : I→K) :
    reading A b (w++u) x=reading A b u (run A w x) := by
  induction w generalizing x with
  | nil=>rfl
  | cons p w ih=>exact ih (act A p x)

end RKResearch.Certified.Graded.ShiftedProbes
