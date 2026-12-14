module

import RKCert.ReviewedNative.ERK7FixedPrefixTenLower
import RKCert.ReviewedNative.GradedPrefix

open RKResearch RKResearch.Certified ERK7FixedPrefixTen

#check @stage_floor_six_prefix
#check @stage_floor
#check @exact_extension_iff
#print axioms stage_floor_six_prefix
#print axioms stage_floor
#print axioms exact_extension_iff

example (R : Type*) [CommRing R] [Nontrivial R] (h : IsUnit (Nat.factorial 7 : R)) :
    IsLeast {s : ℕ | ∃ hs : 6 ≤ s, ∃ d : R, (ERK6FactorialSeven.D : R) * d = 1 ∧
      ∃ X : Matrix (Fin s) (Fin s) R, ∃ w : Fin s → R,
        X.submatrix (Fin.castLE hs) (Fin.castLE hs) =
          (ERK6FactorialSeven.A d).submatrix (Fin.castLE (by decide : 6 ≤ 7))
            (Fin.castLE (by decide : 6 ≤ 7)) ∧
        ERK X ∧ HasOrder 7 X w} 10 := by
  constructor
  · obtain ⟨d, hd, X, w, e, he, ho, _⟩ := exact_extension_iff.mpr h
    exact ⟨by decide, d, hd, X, w,
      congrArg (fun M => Graded.prefixMatrix M (by decide : 6 ≤ 7)) e, he, ho⟩
  · rintro s ⟨hs, d, hd, X, w, e, he, ho⟩
    exact stage_floor_six_prefix hd hs e he ho
