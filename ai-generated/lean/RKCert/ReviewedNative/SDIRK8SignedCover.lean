module

public import RKCert.ReviewedNative.NonsingularActiveStageFloor
public import RKCert.ReviewedNative.SDIRK8SignedHeadIdentities
public import RKCert.ReviewedNative.GradedShiftedWordPrograms
public import RKCert.ReviewedNative.GradedPathHeightAdjacentEdge

@[expose] public section
namespace RKResearch.Certified.Graded.RearRead
open ShiftedWords GradedPathHeight GradedPathHeight.Profile
open scoped Matrix BigOperators
variable {K : Type*} [Field K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem edge_off {i j : Fin s} (ne : i≠j) : edgeMatrix A g i j=A i j := by
  simp [edgeMatrix,ne]

theorem cover_full (o : HasOrder 8 A b) (width : s≤10) (low : A.IsLowerTriangular)
    (nz : g≠0) (hd : ∀ i,A i i=g) {H : ℕ} (D : Profile (edgeMatrix A g) b H) (i : Fin s) : D.active i := by
  have enough : 10≤(NonsingularActiveStageFloor.activeSet A b).card:=
    NonsingularActiveStageFloor.active_floor_field o low (fun j=>(hd j).trans_ne nz) (by decide)
  obtain ⟨t,live,path⟩:=NonsingularActiveStageFloor.active_at_saturation (width.trans enough) i
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact D.output _ live
  | head edge _ ih =>
    exact (D.raises _ _ ih ((edge_off edge.1.ne').trans_ne edge.2)).1

theorem top_sink {H : ℕ} (D : Profile (edgeMatrix A g) b H) (all : ∀ i,D.active i)
    {t : Fin s} (top : D.level t=H) : Sink A t := by
  intro i ne
  by_contra hit
  have e:=(D.raises i t (all i) ((edge_off ne).trans_ne hit)).2
  have h:=D.bound i (all i)
  omega

theorem before_top_only (o : HasOrder 8 A b) (width : s≤10) (low : A.IsLowerTriangular)
    (nz : g≠0) (hd : ∀ i,A i i=g) {k : ℕ} (D : Profile (edgeMatrix A g) b (k+1))
    (all : ∀ i,D.active i) {t j : Fin s} (one : D.Alone (k+1) t) (h : D.level j=k) : OnlyTo A t j := by
  have top:=one.2.1
  have dif : j≠t:=fun e=>by rw [e,top] at h;omega
  have other (i : Fin s) (ne : i≠j) (nt : i≠t) : A i j=0:=by
    by_contra hit
    have up:=D.bound i (all i)
    have r:=(D.raises i j (all i) ((edge_off ne).trans_ne hit)).2
    exact nt (one.2.2 i (all i) (by omega))
  refine ⟨dif,?_,other⟩
  intro no
  have gone : Sink A j:=by
    intro i ne
    by_cases eq : i=t
    · simpa only [eq] using no
    · exact other i ne eq
  exact dif (sinks_unique o width low g nz hd gone (top_sink D all top))

theorem reverseStep_edges (A : Matrix (Fin s) (Fin s) K) (g : K) (w : Fin s→K) (i : Fin s) :
    reverseStep A g w i=∑ j, edgeMatrix A g j i*w j := by
  have eq : reverseStep A g w=w ᵥ* (edgeMatrix A g) := by
    change Aᵀ *ᵥ w-g • w=w ᵥ* (A-g • (1:Matrix (Fin s) (Fin s) K))
    rw [Matrix.mulVec_transpose,Matrix.vecMul_sub,Matrix.vecMul_smul,Matrix.vecMul_one]
  rw [eq]
  change (∑ j,w j*edgeMatrix A g j i)=_
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

theorem sum_tail_only {H : ℕ} (D : Profile (edgeMatrix A g) b H) (all : ∀ i,D.active i)
    {x : Fin s} {w : Fin s→K} (S : Finset (Fin s))
    (contains : ∀ i,D.level x<D.level i → w i≠0 → i∈S) :
    reverseStep A g w x=∑ j∈S,edgeMatrix A g j x*w j := by
  rw [reverseStep_edges]
  apply (Finset.sum_subset (Finset.subset_univ S) ?_).symm
  intro i _ notMem
  by_contra hit
  have tap : edgeMatrix A g i x≠0:=fun e=>hit (by rw [e,zero_mul])
  exact notMem (contains i (D.raises i x (all i) tap).2 (fun e=>hit (by rw [e,mul_zero])))

end RKResearch.Certified.Graded.RearRead
