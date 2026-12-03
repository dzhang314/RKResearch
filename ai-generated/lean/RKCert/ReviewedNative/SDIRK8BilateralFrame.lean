module

public import RKCert.ReviewedNative.SDIRK8SignedTwinGraph
public import RKCert.ReviewedNative.SDIRK8ReflectedSuffixGates

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Bilateral
open GradedPathHeight GradedPathHeight.Profile ShiftedWords RearRead FiveFortyTwo
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}

/-- A common rising labelling of the ten original rows. Its upper twin
need not have the same two vertices as a true incoming-height doubleton.
The forward mean is earned at the true initial heights, before relabelling. -/
structure Frame (A : Matrix (Fin s) (Fin s) K) (b : Fin s→K) (g : K) where
  D : Profile (edgeMatrix A g) b 7
  z : Fin s
  u : Fin s
  v : Fin s
  two : Fin s
  three : Fin s
  four : Fin s
  five : Fin s
  p : Fin s
  q : Fin s
  t : Fin s
  source : D.Alone 0 z
  first : D.PairAt 1 u v
  distinct : nodes A u≠nodes A v
  at2 : D.Alone 2 two
  at3 : D.Alone 3 three
  at4 : D.Alone 4 four
  at5 : D.Alone 5 five
  at6 : D.PairAt 6 p q
  sink : D.Alone 7 t
  ordinary : 2*(nodes A three-g)=3*(nodes A two-g)

variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- The original, unnormalized signed side gives a second mean. The
only division-free cancellation is supplied by a real edge between
the singleton fourth and fifth labels, not by either output weight. -/
theorem Frame.reflected (F : Frame A b g) (o : HasOrder 8 A b) (w : s≤10)
    (low : A.IsLowerTriangular) (nz : g≠0) (hd : ∀ i,A i i=g) :
    2*(1-g-nodes A F.four)=3*(1-g-nodes A F.five) := by
  obtain ⟨i,walk⟩:=(cover_seven o w F.D).1
  obtain ⟨j,k,aj,lj,ak,lk,e⟩:=F.D.edge_at_level walk 4 (by decide)
  rw [F.at4.2.2 j aj lj,F.at5.2.2 k ak lk] at e
  exact fourth_feed_clock o w low nz hd walk F.sink F.at6 F.at5 F.at4.2.1 e

theorem Frame.mean_cuts (F : Frame A b g) (o : HasOrder 8 A b) (w : s≤10)
    (low : A.IsLowerTriangular) (nz : g≠0) (hd : ∀ i,A i i=g) :
    FiveCuts g 2 3 4 5 (nodes A F.two) ((3*nodes A F.two-g)/2)
      ((3*nodes A F.five+g-1)/2) (nodes A F.five) := by
  have p:=F.ordinary
  have q:=F.reflected o w low nz hd
  have front : nodes A F.three=(3*nodes A F.two-g)/2:=by
    apply (eq_div_iff (by norm_num : (2:K)≠0)).mpr
    linear_combination p
  have rear : nodes A F.four=(3*nodes A F.five+g-1)/2:=by
    apply (eq_div_iff (by norm_num : (2:K)≠0)).mpr
    linear_combination -q
  rw [←front,←rear]
  exact five_rows_at_cuts o g F.D (by decide) (by decide) (by decide) F.at2 F.at3 F.at4 F.at5

end RKResearch.Certified.Graded.IntegralWord.Bilateral
