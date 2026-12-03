module

public import RKCert.ReviewedNative.SDIRK8SignedTwinReceiver
public import RKCert.ReviewedNative.SDIRK8SignedCover
public import RKCert.ReviewedNative.GradedPathHeightPairAt

@[expose] public section
namespace RKResearch.Certified.Graded.RearRead
open ShiftedWords GradedPathHeight GradedPathHeight.Profile
open scoped Matrix BigOperators
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}
variable {D : Profile (edgeMatrix A g) b 7}

omit [CharZero K] in
theorem twin_graph_window (o : HasOrder 8 A b) (width : s≤10)
    (low : A.IsLowerTriangular) (nz : g≠0) (hd : ∀ i,A i i=g) {z u v k : Fin s}
    (top : D.Alone 7 z) (pair : D.PairAt 6 u v) (middle : D.level k=5) :
    TwinWindow (reverseStep A g) z u v k (A z u) (A z v)
      (edgeMatrix A g z k) (edgeMatrix A g u k) (edgeMatrix A g v k) := by
  have all:=cover_full o width low nz hd D
  have term:=top_sink D all top.2.1
  have left:=before_top_only o width low nz hd D all top pair.left.2
  have right:=before_top_only o width low nz hd D all top pair.right.2
  refine ⟨strict_at_sink term g (hd _) ,strict_at_neighbor left g (hd _),
    strict_at_neighbor right g (hd _),?_⟩
  intro w
  have inside (i : Fin s) (lt : D.level k < D.level i) (_live : w i≠0) : i∈({z,u,v}:Finset (Fin s)):=by
    have bound:=D.bound i (all i)
    by_cases t : D.level i=7
    · simp [top.2.2 i (all i) t]
    · rcases pair.cover i (all i) (by omega) with h|h <;> simp [h]
  rw [sum_tail_only D all _ inside]
  have zu : z≠u:=left.1.symm
  have zv : z≠v:=right.1.symm
  simp [zu,zv,pair.ne,add_assoc]

omit [CharZero K] in
theorem four_to_five_read {z u v k i : Fin s} (all : ∀ j,D.active j) (top : D.Alone 7 z)
    (pair : D.PairAt 6 u v) (single : D.Alone 5 k) (four : D.level i=4) (w : Fin s→K)
    (z0 : w z=0) (u0 : w u=0) (v0 : w v=0) :
    reverseStep A g w i=edgeMatrix A g k i*w k := by
  have inc (j : Fin s) (lt : D.level i<D.level j) (live : w j≠0) : j∈({k}:Finset (Fin s)):=by
    have h:=D.bound j (all j)
    by_cases aa : D.level j=7
    · exact (live ((congrArg w (top.2.2 j (all j) aa)).trans z0)).elim
    by_cases bb : D.level j=6
    · rcases pair.cover j (all j) bb with e|e
      · exact (live ((congrArg w e).trans u0)).elim
      · exact (live ((congrArg w e).trans v0)).elim
    exact Finset.mem_singleton.mpr (single.2.2 j (all j) (by omega))
  simpa only [Finset.sum_singleton] using sum_tail_only D all _ inc

/-- In a fixed height-seven cover, the two upper donor clocks and the
one height-five carrier constrain every height-four stage that really
feeds that carrier, even if the latter's output weight vanishes. -/
theorem fourth_feed_clock (o : HasOrder 8 A b) (width : s≤10)
    (low : A.IsLowerTriangular) (nz : g≠0) (hd : ∀ i,A i i=g) {lo z u v k i : Fin s}
    (walk : Steps (edgeMatrix A g) b 7 lo) (top : D.Alone 7 z) (pair : D.PairAt 6 u v)
    (mid : D.Alone 5 k) (four : D.level i=4) (feed : edgeMatrix A g k i≠0) :
    2*rearShift A g i=3*rearShift A g k := by
  have all:=cover_full o width low nz hd D
  have term:=top_sink D all top.2.1
  have left:=before_top_only o width low nz hd D all top pair.left.2
  have right:=before_top_only o width low nz hd D all top pair.right.2
  have distinct:=neighbor_clocks o width low g nz hd term left right pair.ne
  have shift_ne : rearShift A g u≠rearShift A g v:=by
    intro e
    apply distinct
    unfold rearShift at e
    linear_combination -e
  have h0 : rearShift A g z=0:=by
    unfold rearShift
    rw [(sink_data o width low g nz hd term).2,sub_self]
  have feed0 : edgeMatrix A g u k≠0 ∨ edgeMatrix A g v k≠0:=by
    obtain ⟨x,y,ax,lx,ay,ly,e⟩:=D.edge_at_level walk 5 (by decide)
    rw [mid.2.2 _ ax lx] at e
    rcases pair.cover _ ay ly with h|h
    · exact Or.inl (h ▸ e)
    · exact Or.inr (h ▸ e)
  obtain ⟨nu,bu⟩:=neighbor_live o width low g nz hd term left
  obtain ⟨nv,bv⟩:=neighbor_live o width low g nz hd term right
  exact (twin_graph_window o width low nz hd top pair mid.2.1).next_shift o width low nz hd
    h0 bu bv (sink_data o width low g nz hd term).1 nu nv shift_ne feed0 feed
    (four_to_five_read all top pair mid four)

end RKResearch.Certified.Graded.RearRead
