module

public import RKCert.ReviewedNative.DIRK12TwoCopiesF13Checks
public import RKCert.ReviewedNative.DIRK12TwoCopiesF13Products
public import RKCert.ReviewedNative.DIRK12TwoCopiesF13ActionsEarly
public import RKCert.ReviewedNative.DIRK12TwoCopiesF13ActionsLate


@[expose] public section

/-! An actual two-copy eleven-scalar DIRK12 over ZMod 13, by complete field flags. -/
namespace RKResearch.Certified.DIRK12TwoCopiesF13

open RKResearch RingFlagReplay FiniteRootedTree
open scoped Matrix
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false


private theorem actionA (k : Nat) (hk : k+1<12) (i : Fin (packet.size k)) :
    checkA packet k i=true := by
  have h : blockA k=true := by
    rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact actA0
    · exact actA1
    · exact actA2
    · exact actA3
    · exact actA4
    · exact actA5
    · exact actA6
    · exact actA7
    · exact actA8
    · exact actA9
    · exact actA10
  exact List.all_eq_true.mp h i (List.mem_finRange i)

private theorem actionC (k : Nat) (hk : k+1<12) (i : Fin (packet.size k)) :
    checkC packet k i=true := by
  have h : blockC k=true := by
    rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact actC0
    · exact actC1
    · exact actC2
    · exact actC3
    · exact actC4
    · exact actC5
    · exact actC6
    · exact actC7
    · exact actC8
    · exact actC9
    · exact actC10
  exact List.all_eq_true.mp h i (List.mem_finRange i)


theorem receipts : Receipts 12 packet where
  node := node_checked
  stepA := actionA
  stepC := actionC
  product := product_receipt
  primitive := primitive_checked
  silent := silent_checked
  scalar := scalar_receipt

def A : Matrix (Fin 18) (Fin 18) K := matrix packet
def b : Fin 18 → K := packet.b

theorem paid : HasOrder 12 A b := order receipts
theorem lowerA : A.IsLowerTriangular := lower packet
theorem first_diag : A 0 0=0 := by decide +kernel
theorem second_ne : A 1 1≠0 := by decide +kernel
theorem not_order_thirteen : ¬ HasOrder 13 A b := by
  intro h
  have H := h (bushyTree 13) (by decide +kernel : ((bushyTree 13).order:Nat)≤13)
  rw [show ((bushyTree 13).factorial:K)=0 by decide +kernel,zero_mul] at H
  exact (show (0:K)≠1 by decide +kernel) H

theorem exactThirteenCharacteristic :
    ∃ (U : Matrix (Fin 18) (Fin 18) K) (w : Fin 18 → K),
      U.IsLowerTriangular ∧ U 0 0 ≠ U 1 1 ∧ HasOrder 12 U w ∧ ¬HasOrder 13 U w :=
  ⟨A,b,lowerA,first_diag ▸ second_ne.symm,paid,not_order_thirteen⟩

theorem second_diag : A 1 1=1 := by decide +kernel

/-- The different two-copy literal also specializes to any nonzero
commutative coefficient ring of characteristic thirteen. -/
theorem exactOverCharacteristicThirteen (R : Type*) [CommRing R] [Nontrivial R]
    [CharP R 13] :
    ∃ (U : Matrix (Fin 18) (Fin 18) R) (w : Fin 18 → R),
      U.IsLowerTriangular ∧ U 0 0=0 ∧ U 1 1=1 ∧
      HasOrder 12 U w ∧ ¬ HasOrder 13 U w := by
  let f : K →+* R := ZMod.castHom (dvd_refl 13) R
  refine ⟨A.map f,f ∘ b,?_,?_,?_,paid.map f,?_⟩
  · intro i j h
    change f (A i j)=0
    rw [lowerA h,map_zero]
  · change f (A 0 0)=0
    rw [first_diag,map_zero]
  · change f (A 1 1)=1
    rw [second_diag,map_one]
  · intro H
    have hf : ((bushyTree 13).factorial : R)=0 := by
      simpa only [map_zero,map_natCast] using
        congrArg f (show ((bushyTree 13).factorial : K)=0 by decide +kernel)
    have h := H (bushyTree 13) (by decide +kernel : ((bushyTree 13).order:Nat)≤13)
    rw [hf,zero_mul] at h
    exact zero_ne_one h

end RKResearch.Certified.DIRK12TwoCopiesF13
#print axioms RKResearch.Certified.DIRK12TwoCopiesF13.exactThirteenCharacteristic
#print axioms RKResearch.Certified.DIRK12TwoCopiesF13.exactOverCharacteristicThirteen
