module

public import RKCert.ReviewedNative.Chronological.AnchoredPrefixPencil
import Lean.Elab.Tactic.Omega

public section

/-! # The detected head stays visible under prefix restrictions

The primitive cannot send a nonzero visible error into the prefix
errors. This holds on every later cut, not just the terminal full block. -/

namespace RKResearch.Certified.Graded.Chronological

open Reverse Matrix

variable {K : Type*} [Field K] {d g : ℕ}

/-- A primitive head read that detects all errors implies joint
detection by the prefix primitive and the prefix quotient at
every later cut. -/
theorem ResidualBand.prefix_primitive_disjoint_of_head_read
    (P : ResidualBand K d g) (tri : ∀ i j, i.val < j.val → P.B i j = 0)
    (origin : ∀ w ∈ P.W, w 0 = 0) {b c : ℕ} (bc : b ≤ c)
    (detect : ∀ w ∈ P.W,
      (∀ v ∈ rowPrefix K (d+1) b ⊓ annih P.primitiveSpace,
        row v (P.primitiveMatrix.mulVecLin w) = 0) → w = 0) :
    Disjoint (prefixPrimitive P.primitiveMatrix P.W c).ker (prefixErrors P.W c) := by
  classical
  let I := PhysicalPrefix (d+1) c
  let ρ : (Fin (d+1) → K) →ₗ[K] (I → K) := LinearMap.funLeft K K Subtype.val
  let M := P.primitiveMatrix
  let L := M.submatrix (Subtype.val : I → Fin (d+1)) (Subtype.val : I → Fin (d+1))
  apply Submodule.disjoint_def.mpr
  intro v kv ev
  obtain ⟨w, hw, rfl⟩ := ev
  have eq0 : (prefixErrors P.W c).mkQ (L.mulVecLin (ρ w)) = 0 :=
    LinearMap.mem_ker.mp kv
  obtain ⟨q, hq, pq⟩ := (Submodule.Quotient.mk_eq_zero _).mp eq0
  have agree (i : Fin (d+1)) (ic : i.val < c) : (M.mulVecLin w) i = q i := by
    by_cases iz : i = 0
    · subst i
      rw [origin q hq]
      change ∑ j, P.B 0 j * w j = 0
      apply Finset.sum_eq_zero
      intro j _
      by_cases jz : j = 0
      · rw [jz, origin w hw, mul_zero]
      · have jp : 0 < j.val := Nat.pos_of_ne_zero fun h => jz (Fin.ext h)
        rw [tri 0 j jp, zero_mul]
    · let i' : I := ⟨i, Nat.pos_of_ne_zero (fun h => iz (Fin.ext h)), ic⟩
      have hp : q i = L.mulVecLin (ρ w) i' := congrFun pq i'
      rw [hp]
      change (∑ j, P.B i j * w j) = ∑ j : I, P.B i j.val * w j.val
      let S (j : Fin (d+1)) := 0 < j.val ∧ j.val < c
      have off : (∑ j : {j : Fin (d+1) // ¬ S j}, P.B i j.val * w j.val) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        by_cases z : j.val = 0
        · rw [z, origin w hw, mul_zero]
        · have low : c ≤ j.val.val := by
            have nz : 0 < j.val.val := Nat.pos_of_ne_zero fun h => z (Fin.ext h)
            exact Nat.le_of_not_gt fun h => j.property ⟨nz,h⟩
          rw [tri i j.val (ic.trans_le low), zero_mul]
      have sum := Fintype.sum_subtype_add_sum_subtype S (fun j => P.B i j * w j)
      rw [off, add_zero] at sum
      exact sum.symm
  have wz : w = 0 := by
    apply detect w hw
    intro u hu
    have same : row u (M.mulVecLin w) = row u q := by
      rw [row_apply,row_apply]
      apply Finset.sum_congr rfl
      intro i _
      by_cases ic : i.val < c
      · rw [agree i ic]
      · rw [mem_rowPrefix.mp hu.1 i (Nat.not_lt_of_ge (bc.trans (Nat.le_of_not_gt ic))), zero_mul, zero_mul]
    rw [same]
    exact mem_annih.mp hu.2 q (Submodule.mem_sup_left hq)
  change ρ w = 0
  rw [wz,map_zero]

/-- In the actual first-deficient allocation every cut after the
start of the terminal block has the constant joint detector needed
by the rational prefix-rank and error-extension arguments. -/
theorem ResidualBand.first_deficient_prefix_primitive_detects_errors
    (P : ResidualBand K d g)
    (tri : ∀ i j, i.val < j.val → P.B i j = 0)
    (origin : ∀ w ∈ P.W, w 0 = 0) (top : P.TopPaid)
    (large : 2 ≤ g) (near : 2*g*g+5*g ≤ d+1) {c : ℕ} (after : g*g+3*g ≤ c) :
    let T := P.bandTransport.vecMulLinear
    let C := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T (C ⊓ annih P.W)
    rowIngress T 0 (e (g-1)+1) (e g) < g →
      Disjoint (prefixPrimitive P.primitiveMatrix P.W c).ker (prefixErrors P.W c) := by
  intro T C e short
  obtain ⟨_,head,_,_,_,read⟩ := P.first_deficient_block tri origin top large near short
  change e g+1 = g*g+3*g at head
  apply P.prefix_primitive_disjoint_of_head_read tri origin after
  change ∀ w ∈ P.W, (∀ v ∈ rowPrefix K (d+1) (e g+1) ⊓ annih P.primitiveSpace,
    row v (P.primitiveMatrix.mulVecLin w)=0) → w=0 at read
  simpa only [head] using read

end RKResearch.Certified.Graded.Chronological
