module

public import RKCert.ReviewedNative.GradedPaddedFibreCounting
public import RKCert.ReviewedNative.SDIRK8NonzeroMarkedProjection

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedProjection
open Polynomial ShiftedWords GradedPathHeight CenteredRead MarkedCell QuadraticKernel
variable {K : Type*} [Field K]

noncomputable def mates (j : Placement) (g x : K) : Finset K := by
  classical exact (candidates g x).filter (fun y=>marked j g x y=0)

theorem mates_card (j : Placement) (g x : K) : (mates j g x).card≤3 := by
  classical exact (Finset.card_filter_le (candidates g x) _).trans (candidates_card _ _)

noncomputable def orderedPairs (j : Placement) (g : K) : Finset (K×K) := by
  classical exact (firstChoices j g).biUnion (fun x=>(mates j g x).image (fun y=>(x,y)))

variable [CharZero K]

theorem first_read_eq_raw {g : K} (ng : g≠0) (x y : K) :
    value dataNNN g x y=rawCubic g x y := by
  exact mul_left_cancel₀ (pow_ne_zero 6 ng) ((cellNNN g x y).symm.trans (scalar_model g x y))

theorem mem_mates {g : K} (ng : g≠0) (j : Placement) (x y : K) : y∈mates j g x ↔
    value dataNNN g x y=0 ∧ marked j g x y=0 := by
  classical
  simp only [mates,Finset.mem_filter,mem_candidates ng,first_read_eq_raw ng]

theorem fibre_multiplicity {g : K} (ng : g≠0) (j : Placement) (x : K) :
    (X-C x)^(mates j g x).card∣projection j g := by
  let : Infinite K:=Infinite.of_injective (fun i : ℕ=>(i:K)) Nat.cast_injective
  have fm : (first (C g) (X:K[X])).map (evalRingHom x)=first g x:=by
    rw [first_map]
    change first ((C g).eval x) ((X:K[X]).eval x)=_
    rw [Polynomial.eval_C,Polynomial.eval_X]
  have om : (other j (C g) (X:K[X])).map (evalRingHom x)=other j g x:=by
    rw [other_map]
    change other j ((C g).eval x) ((X:K[X]).eval x)=_
    rw [Polynomial.eval_C,Polynomial.eval_X]
  apply PaddedProjection.common_fibre_power 3 9 x _ ((mates_card j g x).trans (by decide))
  · rw [fm]
    exact (cut_degrees j g x).1
  · rw [om]
    exact (cut_degrees j g x).2
  · intro y hy
    rw [fm,om,first_read,other_read]
    exact (mem_mates ng j x y).mp hy

theorem orderedPairs_card {g : K} (ng : g≠0) (j : Placement) : (orderedPairs j g).card≤54 := by
  classical
  calc
    _ ≤ ∑x∈firstChoices j g,((mates j g x).image (fun y=>(x,y))).card :=
      Finset.card_biUnion_le
    _ ≤ ∑x∈firstChoices j g,(mates j g x).card:=Finset.sum_le_sum fun _ _=>Finset.card_image_le
    _ ≤ (projection j g).natDegree:=PaddedProjection.total_debit (projection_nonzero j g ng) _
      (fibre_multiplicity ng j)
    _ ≤ 54:=projection_degree j g

theorem mem_orderedPairs {g x y : K} (ng : g≠0) (j : Placement) :
    (x,y)∈orderedPairs j g ↔ value dataNNN g x y=0 ∧ marked j g x y=0 := by
  classical
  constructor
  · intro h
    obtain ⟨a,_,w⟩:=Finset.mem_biUnion.mp h
    obtain ⟨z,hz,eq⟩:=Finset.mem_image.mp w
    cases eq
    exact (mem_mates ng j _ _).mp hz
  · intro h
    exact Finset.mem_biUnion.mpr ⟨x,firstChoices_mem ng h.1 h.2,
      Finset.mem_image.mpr ⟨y,(mem_mates ng j x y).mpr h,rfl⟩⟩

variable {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}

/-- Fifty-four distinct joint openings, without multiplying separate
one-variable counts. Every attained placement uses the same original
spine. No unopened placement and no nine-edge path is eliminated. -/
theorem physical_joint_count (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (g : K) (ng : g≠0) (hd : ∀i,A i i=g) (no : ∀i,¬Steps (edgeMatrix A g) b 9 i) :
    ∃ F : Frame A b g, ∀j : Placement,F.incoming≤j.level.val → j.level.val+F.outgoing≤8 →
      (F.leftShift/g,F.rightShift/g)∈orderedPairs j g ∧ (orderedPairs j g).card≤54 := by
  obtain ⟨F⟩:=physical_frame o w lo g ng hd no
  refine ⟨F,fun j l r=>⟨(mem_orderedPairs ng j).mpr (attained_polynomials F o lo ng hd j l r),
    orderedPairs_card ng j⟩⟩

end RKResearch.Certified.Graded.DepthEight.MarkedProjection
