module
public import ERKNativePhysicalZeroColumnCut
public import RKCert.ReviewedNative.WeightedClockBand

@[expose] public section
namespace RKResearch.Certified.Graded

open RKResearch Reverse WeightedNative RKCert.Endpoint.WeightedClock
open scoped Matrix Classical BigOperators

noncomputable section

variable {K : Type*} [Field K] {s n : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}

theorem physical_crop_transpose_supported (S : Finset (Fin s)) (card : S.card=n)
    (raw : ∀ i∉S,b i=0) :
    mat (physicalCropMatrix S card A).transpose (physicalCropColumn S card b) =
      physicalCropColumn S card (mat A.transpose b) := by
  funext i
  exact physical_crop_sum_supported S card
    (fun j=>A j (physicalCropIndex S card i)*b j)
    (fun j no=>by rw [raw j no,mul_zero])

/-- If retained clocks are untouched and the actual weighted row
has zero omitted reads, its reverse polynomial seed is restricted
literally, not recomputed with clocks on a different support. -/
theorem physical_crop_beta_seed (S : Finset (Fin s)) (card : S.card=n)
    (clear : PhysicalCropNoInput S A) (raw : ∀ i∉S,b i=0) (m k : ℕ) :
    betaSeed (physicalCropMatrix S card A) (physicalCropColumn S card b) m k =
      physicalCropColumn S card (betaSeed A b m k) := by
  have weighted (l : ℕ) :
      reflectedStageWeight (physicalCropMatrix S card A) (physicalCropColumn S card b) l =
        physicalCropColumn S card (reflectedStageWeight A b l) := by
    funext i
    have label := congrFun (physical_crop_reflected_clock S card clear) i
    simp only [reflectedStageWeight,label,physicalCropColumn]
  have masked : ∀ i∉S,reflectedStageWeight A b k i=0 := by
    intro i hi
    simp only [reflectedStageWeight,raw i hi,zero_mul]
  simp only [betaSeed,weighted,physical_crop_transpose_supported S card masked]
  rfl

/-- A row known to vanish on the omitted coordinates retains
exactly all its actual active numerical labels, with repeats no
issue. This is independent of input/output sign. -/
theorem physical_crop_weighted_sites (S : Finset (Fin s)) (card : S.card=n)
    (y h : Fin s→K) (raw : ∀ i∉S,h i=0) :
    weightedSites (physicalCropColumn S card y) (physicalCropColumn S card h) =
      weightedSites y h := by
  ext a
  simp only [mem_weightedSites]
  constructor
  · rintro ⟨i,nz,eq⟩
    exact ⟨physicalCropIndex S card i,nz,eq⟩
  · rintro ⟨i,nz,eq⟩
    have inside : i∈S := by
      by_contra no
      exact nz (raw i no)
    obtain ⟨j,ji⟩ := exists_physical_crop_index S card inside
    exact ⟨j,by simpa only [physicalCropColumn,ji] using nz,
      by simpa only [physicalCropColumn,ji] using eq⟩

#print axioms physical_crop_beta_seed
#print axioms physical_crop_weighted_sites

end
end RKResearch.Certified.Graded
end
