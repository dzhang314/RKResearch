module

public import RKCert.ReviewedNative.SDIRK8LegendreSiteTransfer
public import RKCert.ReviewedNative.SDIRK8NineMissingDefectSupport

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre
open GradedPathHeight ShiftedWords CubicReads FrontRead RearRead Interpolation
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

omit [CharZero K] in
theorem front_shift_zero (F : Frame A b g) : shift A g (F.spine.node 0)=0 := by
  have q:=F.frontChain.window.zero (1:Fin s→K)
  rwa [first_hop] at q

omit [CharZero K] in
theorem original_clocks (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (e : F.Ends) (j : Fin 3) :
    nodes A (site F.spine.node j)=point false g (g*(F.t/g)) j ∧
      nodes A (site F.rearSites j)=point true g (g*(F.u/g)) j := by
  have f : g*(F.t/g)=F.t := by field_simp
  have r : g*(F.u/g)=F.u := by field_simp
  have origin:=front_shift_zero F
  change nodes A (F.spine.node 0)-g*1=0 at origin
  have every:=cover_full o F.width.le lo ng hd F.cover
  have sink:=top_sink F.cover every (F.alone 9).2.1
  have term:=(sink_data o F.width.le lo g ng hd sink).2
  have fm:=e.front_clock
  have rm:=e.rear_clock
  change 1-g-nodes A (F.spine.node 7)=2*F.u at rm
  rw [f,r]
  fin_cases j
  · change nodes A (F.spine.node 0)=g+((0:ℕ):K)*F.t ∧ nodes A (F.spine.node 9)=1-(g+((0:ℕ):K)*F.u)
    constructor <;> simp only [Nat.cast_zero,zero_mul,add_zero]
    · linear_combination origin
    · exact term
  · change nodes A (F.spine.node 1)=g+((1:ℕ):K)*F.t ∧ nodes A (F.spine.node 8)=1-(g+((1:ℕ):K)*F.u)
    rw [Nat.cast_one]
    constructor
    · unfold Frame.t;ring
    · change nodes A (F.spine.node 8)=1-(g+1*(1-g-nodes A (F.spine.node 8)))
      ring
  · change nodes A (F.spine.node 2)=g+2*F.t ∧ nodes A (F.spine.node 7)=1-(g+2*F.u)
    constructor
    · linear_combination fm
    · linear_combination -rm

end RKResearch.Certified.Graded.DepthNine.Legendre
