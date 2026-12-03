module

public import RKCert.ReviewedNative.SDIRK8NineEitherHead
public import RKCert.ReviewedNative.SDIRK8TwoHeadTraceReversal
public import RKCert.ReviewedNative.GradedShiftedMiddleSlotAdvance

@[expose] public section

/-! A delayed head leaves three consecutive singleton sites between the
two true cuts. Read the three original stage clocks without dividing,
then use the independently proved nonzero two-hop sandwich. -/
namespace RKResearch.Certified.Graded.DepthNine
open GradedPathHeight ShiftedWords ShiftedProbes DepthEight.Accelerated DepthEight.ShortFace DepthEight.CenteredRead
open scoped Matrix
variable {K : Type*} [Field K]

namespace ThreeClocks
def stamp0 (g t u : K) := trace g t u [.mark 0,.hop g,.hop g]
def stamp1 (g t u : K) := trace g t u [.hop g,.mark 0,.hop g]
def stamp2 (g t u : K) := trace g t u [.hop g,.hop g,.mark 0]

structure Reads (g t u x y z : K) : Prop where
  first : stamp0 g t u=x*rawD g t u
  middle : stamp1 g t u=y*rawD g t u
  last : stamp2 g t u=z*rawD g t u

theorem of_centered (g t u x y z : K)
    (h₀ : trace g t u [.mark x,.hop g,.hop g]=0)
    (h₁ : trace g t u [.hop g,.mark y,.hop g]=0)
    (h₂ : trace g t u [.hop g,.hop g,.mark z]=0) : Reads g t u x y z := by
  exact ⟨sub_eq_zero.mp ((delete_trace_mark g t u [] [.hop g,.hop g] x).symm.trans h₀),
    sub_eq_zero.mp ((delete_trace_mark g t u [.hop g] [.hop g] y).symm.trans h₁),
    sub_eq_zero.mp ((delete_trace_mark g t u [.hop g,.hop g] [] z).symm.trans h₂)⟩

theorem Reads.recovered {g t u x y z : K} (r : Reads g t u x y z) (live : rawD g t u≠0) :
    stamp0 g t u/rawD g t u=x ∧ stamp1 g t u/rawD g t u=y ∧ stamp2 g t u/rawD g t u=z :=
  ⟨(div_eq_iff live).mpr r.first,(div_eq_iff live).mpr r.middle,(div_eq_iff live).mpr r.last⟩

end ThreeClocks

namespace Frame
variable [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

private theorem triplet (F : Frame A b g) (o : HasOrder 8 A b) {k : ℕ} {i j l : Fin 10}
    (si : F.cover.Alone k (F.spine.node i)) (sj : F.cover.Alone (k+1) (F.spine.node j))
    (sl : F.cover.Alone (k+2) (F.spine.node l)) (f : F.cover.Col k F.frontHead) (r : F.cover.Row (k+2) F.rearHead) :
    ThreeClocks.Reads g F.t F.u (nodes A (F.spine.node i)) (nodes A (F.spine.node j)) (nodes A (F.spine.node l)) := by
  have mark {a : ℕ} {j : Fin 10} (solo : F.cover.Alone a (F.spine.node j)) :
      Allowed F.cover a (.mark (nodes A (F.spine.node j))):=fun m am lm=>congrArg (nodes A) (solo.2.2 m am lm)
  have clear {p q r₀ : Letter K} (ap : Allowed F.cover k p) (aq : Allowed F.cover (k+1) q)
      (ar : Allowed F.cover (k+2) r₀) : trace g F.t F.u [p,q,r₀]=0 := by
    rw [←trace_true o _ _ _ _ (by change 3≤3;decide)]
    exact three_slot_zero F.cover f r ap aq ar
  exact ThreeClocks.of_centered _ _ _ _ _ _ (clear (mark si) rfl rfl)
    (clear rfl (mark sj) rfl) (clear rfl rfl (mark sl))

theorem front_delayed_clocks (F : Frame A b g) (o : HasOrder 8 A b) (ng : g≠0) (h : F.Ends)
    (lost : F.frontHead (F.spine.node 3)=0) :
    rawD g F.t F.u≠0 ∧ ThreeClocks.Reads g F.t F.u
      (nodes A (F.spine.node 4)) (nodes A (F.spine.node 5)) (nodes A (F.spine.node 6)) :=
  ⟨F.delayed_two_live o ng h (Or.inl lost),F.triplet o (k:=4) (F.alone 4) (F.alone 5) (F.alone 6)
    (F.cover.col_without_site (F.alone 3) h.front lost) h.rear⟩

theorem rear_delayed_clocks (F : Frame A b g) (o : HasOrder 8 A b) (ng : g≠0) (h : F.Ends)
    (lost : F.rearHead (F.spine.node 6)=0) :
    rawD g F.t F.u≠0 ∧ ThreeClocks.Reads g F.t F.u
      (nodes A (F.spine.node 3)) (nodes A (F.spine.node 4)) (nodes A (F.spine.node 5)) :=
  ⟨F.delayed_two_live o ng h (Or.inr lost),F.triplet o (k:=3) (F.alone 3) (F.alone 4) (F.alone 5)
    h.front (F.cover.row_without_site (k:=5) (F.alone 6) h.rear lost)⟩

end Frame
end RKResearch.Certified.Graded.DepthNine
