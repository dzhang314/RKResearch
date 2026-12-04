module

public import RKCert.ReviewedNative.SDIRK8LegendreForwardDefects
public import RKCert.ReviewedNative.SDIRK8FivePrefixMoments
public import RKCert.ReviewedNative.GradedPhysicalWeightedAnnihilator
public import RKCert.ReviewedNative.NonsingularEightCubicDefectRank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! Direct ingress for the clean ordinary first opening on the actual
nine-edge frame. Neither a source-only support classification nor the
opposite nonzero opening factor is implicit in this file. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open GradedPathHeight ShiftedWords CubicReads RearRead DelayedRatio Interpolation
open scoped Matrix BigOperators

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- Ordinary clock divided by the actual common diagonal. -/
def ordinaryClock (A : Matrix (Fin s) (Fin s) K) (g : K) (i : Fin s) :=
  nodes A i / g

/-- Reverse clock on the same physical coordinate, divided by the diagonal. -/
def oppositeClock (A : Matrix (Fin s) (Fin s) K) (g : K) (i : Fin s) :=
  (1-nodes A i) / g

/-- The actual normalized first strict column, retaining its source index. -/
def sourceColumn (F : Frame A b g) (i : Fin s) :=
  edgeMatrix A g i (F.spine.node 0) / g

/-- The actual normalized signed quadratic defect. -/
def oppositeDefect (A : Matrix (Fin s) (Fin s) K) (b : Fin s→K) (g : K) (i : Fin s) :=
  signedSecond A b i / g^2

omit [CharZero K] in
theorem raw_beta_rescale (g t : K) (ng : g≠0) :
    rawBeta g t = g^2*beta (t/g) := by
  unfold rawBeta beta
  field_simp [ng]

/-- Vanishing of the ordinary initial quadratic factor pins all nonzero
ordinary defects to the original source clock. This is not a statement
that this clock occurs only at the source. -/
theorem forward_supported_at_source_clock (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) {i : Fin s} (live : D2 A i≠0) :
    nodes A i=g := by
  have law:=(F.original_front_laws o lo ng hd (F.ends o lo ng hd)).line
  rw [Frame.original_front_defect A g,raw_beta_rescale g F.t ng,clean,mul_zero,zero_smul] at law
  have atI:=congrFun law i
  change g^2*((nodes A i-g*1)*D2 A i)=0 at atI
  have e:=((mul_eq_zero.mp atI).resolve_left (pow_ne_zero 2 ng))
  simpa only [mul_one] using sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right live)

/-- The first defect is always (g^2) in the doubled convention.
If the ordinary initial factor vanishes, the next two defects vanish. -/
theorem forward_three (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g) :
    D2 A (F.spine.node 0)=g^2 ∧
    D2 A (F.spine.node 1)=g^2*beta (F.t/g) ∧
    (beta (F.t/g)=0 → D2 A (F.spine.node 2)=0) := by
  obtain ⟨_,read⟩:=forward_defects F o lo ng hd (F.ends o lo ng hd)
  have r0:=read 0
  have r1:=read 1
  have r2:=read 2
  change D2 A (F.spine.node 0)/g^2=1 at r0
  change D2 A (F.spine.node 1)/g^2=beta (F.t/g) at r1
  change D2 A (F.spine.node 2)/g^2=thirdNumerator (F.t/g)/feed (F.t/g) at r2
  refine ⟨?_,?_,?_⟩
  · simpa only [one_mul] using (div_eq_iff (pow_ne_zero 2 ng)).mp r0
  · exact ((div_eq_iff (pow_ne_zero 2 ng)).mp r1).trans (mul_comm _ _)
  · intro clean
    rw [thirdNumerator,clean,neg_zero,zero_mul,zero_div] at r2
    exact (div_eq_zero_iff.mp r2).resolve_right (pow_ne_zero 2 ng)

private theorem source_vec (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (sourceOnly : ∀i, i≠F.spine.node 0 → D2 A i=0) :
    D2 A = g^2 • (Pi.single (F.spine.node 0) (1:K)) := by
  funext i
  by_cases h : i=F.spine.node 0
  · rw [h,(forward_three F o lo ng hd).1,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
  · rw [sourceOnly i h,Pi.smul_apply,Pi.single_eq_of_ne h,smul_eq_mul,mul_zero]

/-- The extra source-only premise has two useful concrete consequences:
the literal source output weight vanishes, and the normalized first
strict column is an actual cubic zero-profile column. -/
theorem source_only_column (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (sourceOnly : ∀i, i≠F.spine.node 0 → D2 A i=0) :
    b (F.spine.node 0)=0 ∧ sourceColumn F ∈zeroSpace A 3 := by
  have d0:=(forward_three F o lo ng hd).1
  have wt:=probe_zeroSpace o (k:=0) (by decide : 0+2+1≤8) (monomialStageDefect_mem A 1)
  change (∑ i,(b i*nodes A i^0)*D2 A i)=0 at wt
  simp only [pow_zero,mul_one] at wt
  have atSource : (∑ i,b i*D2 A i)=b (F.spine.node 0)*D2 A (F.spine.node 0) :=
    Finset.sum_eq_single (F.spine.node 0)
      (fun i _ hi=>by rw [sourceOnly i hi,mul_zero])
      (fun absent=>False.elim (absent (Finset.mem_univ _)))
  have paid:=atSource.symm.trans wt
  refine ⟨(mul_eq_zero.mp paid).resolve_right (d0.trans_ne (pow_ne_zero 2 ng)),?_⟩
  have deq:=source_vec F o lo ng hd sourceOnly
  have h:=FivePrefix.hop_zero A g (monomialStageDefect_mem A 1)
  change edgeMatrix A g *ᵥ D2 A ∈zeroSpace A 3 at h
  rw [deq,Matrix.mulVec_smul,Matrix.mulVec_single_one] at h
  have colNormalize : sourceColumn F = (g^2*g)⁻¹ • (g^2 • (edgeMatrix A g).col (F.spine.node 0)) := by
    funext i
    change edgeMatrix A g i (F.spine.node 0)/g = (g^2*g)⁻¹*(g^2*edgeMatrix A g i (F.spine.node 0))
    field_simp [ng]
  rw [colNormalize]
  exact (zeroSpace A 3).smul_mem _ h

private theorem opposite_mark (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g) (i : Fin s) :
    g^2*((1-g-nodes A i)*signedSecond A b i)=
      (g^2*beta (F.u/g))*reverseStep A g (signedSecond A b) i := by
  have law:=(F.original_rear_laws o lo ng hd).line
  rw [Frame.original_rear_defect A b g (actual_first_signed o F.width.le lo g ng hd),
    raw_beta_rescale g F.u ng] at law
  exact congrFun law i

/-- Without a nonzero opposite factor, the actual signed defect is
supported on the original sink clock. Since its sum is zero and the
sink entry is nonzero, at least one other stage at that clock is required.
No individual nonzero weight at the additional stage is claimed. -/
theorem opposite_zero_occupies_second_sink (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.u/g)=0) :
    ∃i, i≠F.spine.node 9 ∧ nodes A i=1-g ∧ signedSecond A b i≠0 := by
  let z:=F.spine.node 9
  let q:=signedSecond A b
  have every:=cover_full o F.width.le lo ng hd F.cover
  have sink:=top_sink F.cover every (F.alone 9).2.1
  have qz : q z≠0 :=
    (second_at_sink (b:=b) sink g (hd _) (sink_data o F.width.le lo g ng hd sink).2).trans_ne
      (mul_ne_zero (pow_ne_zero 2 ng) F.spine.terminal)
  have q5 : q∈silentRows A 5:=by
    rw [show q=signedSecond A b from rfl,←second_combo]
    exact (term_membership o).2.1
  have ones : (1:Fin s→K)∈treeSpace A 5 := by
    have h:=Φ_mem_treeSpace A .leaf (j:=5) (by simp)
    simpa using h
  have sum : (∑i,q i)=0 := by
    have e:=mem_silent.mp q5 1 ones
    simpa only [row_apply,dotProduct,Pi.one_apply,mul_one] using e
  by_contra absent
  have zeros (i : Fin s) (ne : i≠z) : q i=0 := by
    by_contra live
    have e:=opposite_mark F o lo ng hd i
    rw [clean,mul_zero,zero_mul] at e
    have k:=((mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (pow_ne_zero 2 ng))).resolve_right live)
    exact absent ⟨i,ne,(sub_eq_zero.mp k).symm,live⟩
  have atSink : (∑ i,q i)=q z := Finset.sum_eq_single z (fun i _ hi=>zeros i hi)
    (fun missing=>False.elim (missing (Finset.mem_univ _)))
  exact qz (atSink.symm.trans sum)

/-- Distinctness of the source clock alone suffices for the source-only
premise; the global physical zero-count theorem is another route. -/
theorem source_only_of_unique_source_clock (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) (unique : ∀i,nodes A i=g → i=F.spine.node 0)
    {i : Fin s} (ne : i≠F.spine.node 0) : D2 A i=0 := by
  by_contra h
  exact ne (unique i (forward_supported_at_source_clock F o lo ng hd clean h))

/-- Actual uniqueness of the sink clock is sufficient for the opposite
factor guard, even when no condition is known on the forward defect. -/
theorem opposite_factor_of_unique_sink_clock (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (unique : ∀i,nodes A i=1-g → i=F.spine.node 9) :
    beta (F.u/g)≠0 := by
  intro h
  obtain ⟨i,ne,clock,_⟩:=opposite_zero_occupies_second_sink F o lo ng hd h
  exact ne (unique i clock)

/-- Weighted original source taps are an affine function of the
opposite clock times the actual signed defect. Only the global opening
factor and two actual signed pivot reads are divided out; no individual
weight of an arbitrary site is divided out. -/
theorem weighted_source_affine (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (sourceOnly : ∀i, i≠F.spine.node 0 → D2 A i=0) (opposite : beta (F.u/g)≠0) :
    ∃a d : K,∀i,b i*sourceColumn F i=
      (a+d*oppositeClock A g i)*oppositeDefect A b g i := by
  let z:=F.spine.node 9
  let j:=F.spine.node 8
  let q:=signedSecond A b
  let v:=reverseStep A g q
  let wt:=fun i=>b i*sourceColumn F i
  have every:=cover_full o F.width.le lo ng hd F.cover
  have sink:=top_sink F.cover every (F.alone 9).2.1
  have near:=before_top_only (k:=8) o F.width.le lo ng hd F.cover every (F.alone 9) (F.alone 8).2.1
  have nzq : q z≠0 :=
    (second_at_sink (b:=b) sink g (hd _) (sink_data o F.width.le lo g ng hd sink).2).trans_ne
      (mul_ne_zero (pow_ne_zero 2 ng) F.spine.terminal)
  have zv : v z=0 := strict_at_sink sink g (hd _) q
  have nzv : v j≠0 :=
    (strict_at_neighbor near g (hd _) q).trans_ne (mul_ne_zero near.2.1 nzq)
  obtain ⟨q4,v4,_⟩:=shifted_paid o g
  have w4 : wt∈silentRows A 4 :=
    weighted_silent o (by decide : 3+4+1≤8) (source_only_column F o lo ng hd sourceOnly).2
  let m:=wt z/q z
  let n:=(wt j-m*q j)/v j
  have e : wt-(m • q+n • v)=0 := by
    apply zero_from_two_reads (rank_eight_silent o F.width.le lo (fun i=>(hd i).trans_ne ng)).2.2.1
      q4 v4 ((silentRows A 4).sub_mem w4
        ((silentRows A 4).add_mem ((silentRows A 4).smul_mem _ q4) ((silentRows A 4).smul_mem _ v4)))
      nzq zv nzv
    · change wt z-(m*q z+n*v z)=0
      dsimp only [m]
      rw [zv,mul_zero,add_zero,div_mul_cancel₀ _ nzq,sub_self]
    · change wt j-(m*q j+n*v j)=0
      dsimp only [n]
      rw [div_mul_cancel₀ _ nzv]
      ring
  have vread (i : Fin s) : v i=(1-g-nodes A i)*q i/beta (F.u/g) := by
    have raw:=opposite_mark F o lo ng hd i
    change g^2*((1-g-nodes A i)*q i)=(g^2*beta (F.u/g))*v i at raw
    have law:=mul_left_cancel₀ (pow_ne_zero 2 ng) (raw.trans (mul_assoc _ _ _))
    exact (eq_div_iff opposite).mpr ((mul_comm _ _).trans law.symm)
  refine ⟨g^2*(m-n*g/beta (F.u/g)),g^3*n/beta (F.u/g),fun i=>?_⟩
  have r:=congrFun (sub_eq_zero.mp e) i
  change b i*sourceColumn F i=m*q i+n*v i at r
  rw [r,vread]
  change m*q i+n*((1-g-nodes A i)*q i/beta (F.u/g))=
    (g^2*(m-n*g/beta (F.u/g))+(g^3*n/beta (F.u/g))*((1-nodes A i)/g))*(q i/g^2)
  field_simp [ng]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
