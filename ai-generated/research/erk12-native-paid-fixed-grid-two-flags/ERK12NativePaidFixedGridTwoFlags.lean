module
public import ERK12NativePaidFixedGridEvents

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial RKCert.Endpoint CardinalPair
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K] {d : ℕ}

/-- Locate the two literal measured transitions which use degrees
two and one. In the second input, the empty support option is
excluded by its earlier measured last model event. Every nonempty
proper support is excluded by the paid central linear flag. -/
theorem literal_paid_fixed_grid_two_full_flags
    {c : Fin d→K} {U : Submodule K (Fin d→K)} {v : K→Fin d→K}
    {cut : Fin d} {M : Finset K} (five : M.card=5)
    (model : ∀ x∈M,originalLobattoClockD x=0) (x0 : ∀ x∈M,x≠0)
    {κ : K→K} (nz : ∀ x∈M,κ x≠0) {cap : ℕ} (two : 2≤cap)
    (enough : cap≤(clockBlockEventSet c U v cut.val).card)
    (paid : LiteralPaidFixedGrid c U v cut M κ cap) :
    ∃ (a b : K) (z : K→K), b≠a ∧
      a∈clockBlockEventSet c U v cut.val ∧ b∈clockBlockEventSet c U v cut.val ∧
      (∀ x∈M,z x≠0) ∧
      Nonempty (AnchoredDerivativeFamily M a z 2) ∧
      Nonempty (AnchoredDerivativeFamily M b (fun x=>(x-a)*z x) 1) := by
  let B := clockBlockEventSet c U v
  have plenty : cap-1≤(B cut.val).card := by
    change cap≤(B cut.val).card at enough
    omega
  obtain ⟨i,o,oc,jump,ic,occ,fresh,shape⟩ :=
    literal_clock_block_event_threshold (c:=c) (U:=U) (v:=v) cut
      (by omega : 0<cap-1) plenty
  change (B i.val).card+1=cap-1 at ic
  change (B o.val).card=cap-1 at occ
  change B o.val=insert (c i) (B i.val) at shape
  have firstSize : (B i.val).card+2=cap := by omega
  have icut : B cut.val≠B o.val := by
    change cap≤(B cut.val).card at enough
    intro same
    rw [same,occ] at enough
    omega
  obtain ⟨j,p,oj,pc,leap,plateau,fresh2,shape2⟩ :=
    clock_block_event_set_next_step (c:=c) (U:=U) (v:=v) oc icut
  change B j.val=B o.val at plateau
  change B p.val=insert (c j) (B j.val) at shape2
  have secondSize : (B j.val).card+1=cap := by rw [plateau,occ]; omega
  have ij : i.val≤j.val := by
    have oj' : o.val≤j.val := oj
    omega
  have jc : j≤cut := (show j≤p from by change j.val≤p.val; omega).trans pc
  let Z := clockGridWeight κ (B i.val)
  let W := clockGridWeight κ (B j.val)
  have p1 := paid i o oc jump fresh shape 2 firstSize
  have p2 := paid j p pc leap fresh2 shape2 1 secondSize
  have allRetained (x : K) (xm : x∈M) : x∉B j.val := by
    intro sunk
    by_cases all : M⊆B j.val
    · have beforeEnough : (B j.val).card≤cap+1 := by omega
      exact literal_paid_grid_all_models_early_false jc five model x0 nz beforeEnough all paid
    · obtain ⟨g,gm,gs⟩ := Finset.not_subset.mp all
      have alive : W g≠0 := (clock_grid_weight_ne_iff (B j.val) (nz g gm)).mpr gs
      have dead : W x=0 := by
        by_contra still
        exact ((clock_grid_weight_ne_iff (B j.val) (nz x xm)).mp still) sunk
      exact anchored_linear_partial_support_exit M five model x0 W (c j) gm alive xm dead p2
  have subs : B i.val⊆B j.val := clock_block_event_set_mono c U v ij
  have znz (x : K) (xm : x∈M) : Z x≠0 :=
    (clock_grid_weight_ne_iff (B i.val) (nz x xm)).mpr (fun seen=>allRetained x xm (subs seen))
  have wnz (x : K) (xm : x∈M) : W x≠0 :=
    (clock_grid_weight_ne_iff (B j.val) (nz x xm)).mpr (allRetained x xm)
  have wEq : W=fun x=>(x-c i)*Z x := by
    change clockGridWeight κ (B j.val)=fun x=>(x-c i)*clockGridWeight κ (B i.val) x
    rw [plateau,shape]
    exact clock_grid_weight_insert κ (B i.val) fresh
  have F := anchored_grid_forward_gives_derivative_family M five x0 Z (c i) 2 M
    (fun _ h=>h) (by omega) znz p1
  have G := anchored_grid_forward_gives_derivative_family M five x0 W (c j) 1 M
    (fun _ h=>h) (by omega) wnz p2
  rw [wEq] at G
  have aPrev : c i∈B j.val := by rw [plateau,shape]; exact Finset.mem_insert_self _ _
  have different : c j≠c i := by
    intro same
    exact fresh2 (by rw [same]; exact aPrev)
  have aEnd : c i∈B cut.val := clock_block_event_set_mono c U v jc aPrev
  have bEnd : c j∈B cut.val := clock_block_event_set_mono c U v pc
    (by change c j∈B p.val; rw [shape2]; exact Finset.mem_insert_self _ _)
  exact ⟨c i,c j,Z,different,aEnd,bEnd,znz,F,G⟩

#print axioms literal_paid_fixed_grid_two_full_flags
end
end RKResearch.Certified.Graded.ERK12
end
