module

import RKCert.ReviewedNative.Chronological.WordRankStep
import RKCert.ReviewedNative.Chronological.VirtualOrigin

open RKResearch RKResearch.Certified.Graded RKResearch.Certified.Graded.Chronological
open RKResearch.Certified.Graded.Reverse Module

#check @virtual_origin_jump
#print axioms virtual_origin_jump
#check @paid_moment_jump
#print axioms paid_moment_jump
#check @HasACWordOrder.two_sided_rank_step
#print axioms HasACWordOrder.two_sided_rank_step

variable {K : Type*} [Field K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}

example (h : HasACWordOrder 256 A b) (tri : ∀ i j, i.val < j.val + 1 → A i j = 0) :
    finrank K (acWordZeroSpace A 1) + 1 ≤ finrank K (acWordZeroSpace A 2) ∧
    finrank K (primitiveBack A b 0) + 1 ≤ finrank K (primitiveBack A b 1) :=
  h.two_sided_rank_step (e:=1) (n:=0) (d:=1) (k:=1)
    (by decide) tri (by decide) (by decide) (by decide) (by decide) (by decide)

example (h : HasACWordOrder 256 A b) (tri : ∀ i j, i.val < j.val + 0 → A i j = 0) :
    finrank K (acWordZeroSpace A 2) + 1 ≤ finrank K (acWordZeroSpace A 3) ∧
    finrank K (primitiveBack A b 1) + 1 ≤ finrank K (primitiveBack A b 2) :=
  h.two_sided_rank_step (e:=0) (n:=1) (d:=2) (k:=1)
    (by decide) tri (by decide) (by decide) (by decide) (by decide) (by decide)

example (h : HasACWordOrder 256 A b) (tri : ∀ i j, i.val < j.val + 1 → A i j = 0) :
    finrank K (acWordZeroSpace A 5) + 2 ≤ finrank K (acWordZeroSpace A 6) ∧
    finrank K (primitiveBack A b 4) + 2 ≤ finrank K (primitiveBack A b 5) :=
  h.two_sided_rank_step (e:=1) (n:=4) (d:=6) (k:=2)
    (by decide) tri (by decide) (by decide) (by decide) (by decide) (by decide)

example (h : HasACWordOrder 256 A b) (tri : ∀ i j, i.val < j.val + 1 → A i j = 0) :
    finrank K (acWordZeroSpace A 6) + 2 ≤ finrank K (acWordZeroSpace A 7) ∧
    finrank K (primitiveBack A b 5) + 2 ≤ finrank K (primitiveBack A b 6) :=
  h.two_sided_rank_step (e:=1) (n:=5) (d:=6) (k:=2)
    (by decide) tri (by decide) (by decide) (by decide) (by decide) (by decide)

example (h : HasACWordOrder 256 A b) (tri : ∀ i j, i.val < j.val + 0 → A i j = 0) :
    finrank K (acWordZeroSpace A 127) + 7 ≤ finrank K (acWordZeroSpace A 128) ∧
    finrank K (primitiveBack A b 126) + 7 ≤ finrank K (primitiveBack A b 127) :=
  h.two_sided_rank_step (e:=0) (n:=126) (d:=104) (k:=7)
    (by decide) tri (by decide) (by decide) (by decide) (by decide) (by decide)

example (h : HasACWordOrder 256 A b) (tri : ∀ i j, i.val < j.val + 1 → A i j = 0) :
    finrank K (acWordZeroSpace A 127) + 8 ≤ finrank K (acWordZeroSpace A 128) ∧
    finrank K (primitiveBack A b 126) + 8 ≤ finrank K (primitiveBack A b 127) :=
  h.two_sided_rank_step (e:=1) (n:=126) (d:=120) (k:=8)
    (by decide) tri (by decide) (by decide) (by decide) (by decide) (by decide)
