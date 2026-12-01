module
public import ERKNativeClockBlockSelectedEvents
public import ERK12NativeSmallActiveCardinalExit
public import ERKNativeFiniteClockFactors

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial RKCert.Endpoint CardinalPair
open scoped Classical
noncomputable section
variable {K : Type*} [Field K]

/-- Scalar model input at a literal event hull. The independently
calibrated seed is distinct from the product of actual removed clocks. -/
def clockGridWeight (κ : K→K) (B : Finset K) (x : K) : K :=
  κ x*(finiteClockFactors B).eval x

theorem clock_grid_weight_ne_iff {κ : K→K} (B : Finset K) {x : K} (nz : κ x≠0) :
    clockGridWeight κ B x≠0 ↔ x∉B := by
  constructor
  · intro w seen
    exact w (by rw [clockGridWeight,finite_clock_factors_eval_zero B seen,mul_zero])
  · intro off
    exact mul_ne_zero nz (finite_clock_factors_eval_nonzero B off)

theorem clock_grid_weight_insert (κ : K→K) (B : Finset K) {a : K} (fresh : a∉B) :
    clockGridWeight κ (insert a B)=fun x=>(x-a)*clockGridWeight κ B x := by
  funext x
  simp only [clockGridWeight,finite_clock_factors_insert B fresh,eval_mul,eval_sub,eval_X,eval_C]
  ac_rfl

variable [CharZero K] {d : ℕ}

/-- Original one-row chronology is part of the interface. The
input degree is the exact current capacity minus distinct measured
events, and the outgoing weight factors the actual new clock. -/
def LiteralPaidFixedGrid (c : Fin d→K) (U : Submodule K (Fin d→K)) (v : K→Fin d→K)
    (cut : Fin d) (M : Finset K) (κ : K→K) (cap : ℕ) : Prop :=
  ∀ i o : Fin d,o≤cut → o.val=i.val+1 →
    c i∉clockBlockEventSet c U v i.val →
    clockBlockEventSet c U v o.val=insert (c i) (clockBlockEventSet c U v i.val) →
    ∀ s : ℕ,(clockBlockEventSet c U v i.val).card+s=cap →
      ∀ P : K[X],P.natDegree≤s → ∃ R : K[X],R.natDegree≤s ∧
        ∀ x∈M,(primitive (anchoredGridInput M (clockGridWeight κ (clockBlockEventSet c U v i.val)) P)).eval x=
          (x-c i)*clockGridWeight κ (clockBlockEventSet c U v i.val) x*R.eval x

/-- If all five selected model clocks had been measured by an
input plateau with room for the earlier last model transition,
go back to that true literal row. It still has exactly one
surviving cardinal column, whose primitive cannot clear the
other original selected labels. -/
theorem literal_paid_grid_all_models_early_false
    {c : Fin d→K} {U : Submodule K (Fin d→K)} {v : K→Fin d→K}
    {cut stop : Fin d} (earlier : stop≤cut) {M : Finset K} (five : M.card=5)
    (model : ∀ x∈M,originalLobattoClockD x=0) (x0 : ∀ x∈M,x≠0)
    {κ : K→K} (nz : ∀ x∈M,κ x≠0) {cap : ℕ}
    (small : (clockBlockEventSet c U v stop.val).card≤cap+1)
    (all : M⊆clockBlockEventSet c U v stop.val)
    (paid : LiteralPaidFixedGrid c U v cut M κ cap) : False := by
  let B := clockBlockEventSet c U v
  obtain ⟨i,o,oc,jump,inc,fresh,shape,single⟩ :=
    literal_last_selected_clock_event (c:=c) (U:=U) (v:=v) (by omega : 0<M.card) all
  have previous : (B i.val).card+1=(B o.val).card := by
    change B o.val=insert (c i) (B i.val) at shape
    rw [shape,Finset.card_insert_of_notMem fresh]
  have le : (B o.val).card≤(B stop.val).card :=
    Finset.card_le_card (clock_block_event_set_mono c U v oc)
  have capI : (B i.val).card≤cap := by
    change (B stop.val).card≤cap+1 at small
    omega
  let s := cap-(B i.val).card
  have size : (B i.val).card+s=cap := Nat.add_sub_of_le capI
  let S := M \ B i.val
  have sub : S⊆M := Finset.sdiff_subset
  let Z := clockGridWeight κ (B i.val)
  have support (x : K) (xm : x∈M) : x∈S ↔ Z x≠0 := by
    change x∈M \ B i.val ↔ clockGridWeight κ (B i.val) x≠0
    rw [clock_grid_weight_ne_iff (B i.val) (nz x xm),Finset.mem_sdiff]
    exact ⟨And.right,fun h=>⟨xm,h⟩⟩
  have live : S.Nonempty := ⟨c i,Finset.mem_sdiff.mpr ⟨inc,fresh⟩⟩
  have one : S.card=1 := by
    change (M \ B i.val).card=1
    rw [single,Finset.card_singleton]
  obtain ⟨y,ym,diff⟩ := Finset.exists_mem_ne (show 1<M.card by omega) (c i)
  have yb : y∈B i.val := by
    by_contra absent
    have m : y∈M \ B i.val := Finset.mem_sdiff.mpr ⟨ym,absent⟩
    rw [single,Finset.mem_singleton] at m
    exact diff m
  have dead : Z y=0 := by
    by_contra still
    exact ((clock_grid_weight_ne_iff (B i.val) (nz y ym)).mp still) yb
  apply anchored_small_active_cardinal_exit M five model x0 Z (c i) s S sub support live
    (by omega) ym dead
  exact paid i o (oc.trans earlier) jump fresh shape s size

#print axioms literal_paid_grid_all_models_early_false
end
end RKResearch.Certified.Graded.ERK12
end
