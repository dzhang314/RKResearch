module

import RKCert.ReviewedNative.ACWordDIRKUniform
import RKCert.ReviewedNative.ACWordDIRKWindowStep

open RKResearch.Certified.Graded RKResearch.Certified.StagePadding
open scoped Matrix

-- Both anchored payments exact, no extra assumptions on the chosen row.
example {K : Type*} [Field K] {s : ℕ}
    {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K} {o : Fin (s+1)}
    (ha : A.IsLowerTriangular) (h : HasACWordOrder 6 A b) (zeroRow : ∀ i, A o i = 0) :
    Module.finrank K (acWordZeroSpace A 3) + 1 ≤ Module.finrank K (acWordZeroSpace A 4) :=
  dirk_acWord_anchored_weak_window_jump (d:=3) (k:=1) ha h zeroRow
    (by decide) (by decide) (by decide) (by decide) (by decide)

example {R : Type*} [CommSemiring R] {s p : ℕ}
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R} :
    HasACWordOrder p (zeroPadMatrix A (s+1)) (zeroPadVec b (s+1)) ↔
      HasACWordOrder p A b :=
  hasACWordOrder_zeroPad_iff (Nat.le_succ s)

example {ι R : Type*} [Fintype ι] [CommRing R] (A : Matrix ι ι R) :
    (coeffEval A 14).range ⊔ acWordZeroSpace A 15 ≤ acWordSpace A 15 :=
  acWordMidpoint_le_wordSpace A (by decide)

#check HasACWordOrder.dirk_uniform_stages_field
#check HasACWordOrder.dirk_uniform_stages
#print axioms dirk_acWord_anchored_weak_window_jump
#print axioms hasACWordOrder_zeroPad_iff
#print axioms acWordMidpoint_le_wordSpace
