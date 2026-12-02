module

public import RKCert.ReviewedNative.SDIRK9GradedMatrixFrame
public import RKCert.ReviewedNative.SDIRK9GradedMulSelect
public import RKCert.ReviewedNative.QuadraticPairHalfBankOrder
public import RKCert.ReviewedNative.RootedTreeHalfBankCoordinates

@[expose] public section

/-! Identify the finite 14-by-14 matrices used by the scalar checks with
the physical operations: one graded stage action, followed by multiplication
in the five actual quadratic slots and the three scalar slots. The affine
coordinate is independent and none of these identifications divides by a tap. -/
namespace RKResearch.Certified.SDIRK9Graded
open SDIRK9ThirteenPhysicalLayout QuadraticPairStage AffineLastMatrix RootedTreeHalfBank
open scoped Matrix
variable {F : Type*} [Field F]

def stateEquiv : SlotState (Fin 3) (Fin 5) F ≃ₗ[F] (Axis→F) :=
  packedEquiv physicalOrder

def pairPValue (D : Symbols) (f : Nat→F) (i : Fin 5) : F := f (D.prod (pairBase i))
def pairSValue (D : Symbols) (f : Nat→F) (i : Fin 5) : F := f (D.sum (pairBase i))

def siteStage (D : Symbols) (f : Nat→F) : Matrix Site Site F :=
  (denseBase D f).submatrix physicalOrder.symm physicalOrder.symm
def siteOutput (D : Symbols) (f : Nat→F) (i : Site) : F := f (D.w (ordinal i))

theorem packed_matrix_action (M : Matrix Site Site F) (z : F) (x : Axis→F) :
    extend (M.submatrix physicalOrder physicalOrder) z *ᵥ x =
    stateEquiv (M *ᵥ (stateEquiv.symm x).1,z*(stateEquiv.symm x).2) := by
  funext h
  induction h using Fin.lastCases with
  | last =>
    rw [mul_last]
    change z*x (Fin.last 13)=pack physicalOrder
      (M *ᵥ (stateEquiv.symm x).1,z*x (Fin.last 13)) (Fin.last 13)
    exact (pack_last physicalOrder (M *ᵥ (stateEquiv.symm x).1,z*x (Fin.last 13))).symm
  | cast i =>
    rw [mul_front]
    change ((M.submatrix physicalOrder physicalOrder) *ᵥ fun j=>x j.castSucc) i=
      pack physicalOrder _ i.castSucc
    rw [pack_front,Matrix.submatrix_mulVec_equiv]
    rfl

omit [Field F] in
theorem base_reindexed (D : Symbols) (f : Nat→F) :
    (siteStage D f).submatrix physicalOrder physicalOrder=denseBase D f := by
  ext i j
  change denseBase D f (physicalOrder.symm (physicalOrder i)) (physicalOrder.symm (physicalOrder j))=_
  simp only [physicalOrder.symm_apply_apply]

theorem grade_action (D : Symbols) (f : Nat→F) (n : Nat) (x : Axis→F) :
    gradeMatrix D f n *ᵥ x=
      stateEquiv ((n:F) • (siteStage D f *ᵥ (stateEquiv.symm x).1),(stateEquiv.symm x).2) := by
  have e:=packed_matrix_action ((n:F) • siteStage D f) 1 x
  have mat : (((n:F) • siteStage D f : Matrix Site Site F).submatrix physicalOrder physicalOrder)=
      (n:F) • denseBase D f := by
    change (n:F) • (siteStage D f).submatrix physicalOrder physicalOrder=(n:F) • denseBase D f
    rw [base_reindexed]
  change extend ((n:F) • denseBase D f) 1 *ᵥ x=_
  simpa only [mat,Matrix.smul_mulVec,one_mul] using e

theorem siteStage_action (D : Symbols) (f : Nat→F) (x : Site→F) (i : Fin 13) :
    (siteStage D f *ᵥ x) (physicalOrder i)=(denseBase D f *ᵥ (x ∘ physicalOrder)) i := by
  rw [siteStage,Matrix.submatrix_mulVec_equiv]
  simp only [Function.comp_apply,Equiv.symm_symm,physicalOrder.symm_apply_apply]

variable {D : Symbols} {f : Nat→F}

theorem Paid.times_matrix (P : Paid D f) (v : Bool) (n : Nat) (a : Fin (loCount n)) :
    timesMat D f v n a =
    extend ((multiplyMatrix (storedOperand D f v n a) (mixedAt D f v n a) (addedAt D f v n a)).submatrix
      physicalOrder physicalOrder) (f (D.operand v n a 13)) := by
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last =>
      rw [ll]
      change f (D.mulEntry v n a 13 13)=_
      rw [← numeric_symbol,finite_edge_classes.2]
      rfl
    | cast j =>
      rw [lf]
      change f (D.mulEntry v n a 13 j)=_
      rw [← numeric_symbol,(finite_edge_classes.1 j).2]
      exact P.zero
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      rw [fl]
      change f (D.mulEntry v n a i 13)=_
      rw [← numeric_symbol,(finite_edge_classes.1 i).1]
      exact P.zero
    | cast j =>
      rw [ff]
      change f (D.mulEntry v n a i j)=_
      rw [← numeric_symbol,finite_classes]
      exact physical_symbol D f P.zero v n a _ _

theorem first_base : ∀ d : Fin 5,first (pairBase d)=true := by decide +kernel

theorem Paid.times_action (P : Paid D f) (v : Bool) (n : Nat) (a : Fin (loCount n)) (x : Axis→F) :
    timesMat D f v n a *ᵥ x=
      stateEquiv (timesSlots (pairPValue D f) (pairSValue D f) (storedOperand D f v n a) (stateEquiv.symm x).1,
        f (D.operand v n a 13)*(stateEquiv.symm x).2) := by
  have h (d : Fin 5) := P.pair v n a (ordinal (.inr (d,false))) (first_base d)
  rw [P.times_matrix,packed_matrix_action,multiply_action (pairPValue D f) (pairSValue D f)]
  · intro d
    simpa only [mixedAt,pairPValue,storedOperand,base_successor,pairBase] using (h d).1
  · intro d
    simpa only [addedAt,pairSValue,storedOperand,base_successor,pairBase] using (h d).2

theorem operand_unacted (D : Symbols) (f : Nat→F) (n : Nat) (a : Fin (loCount n)) :
    storedOperand D f false n a=(stateEquiv.symm (lowVec D f n a)).1 := by
  funext i
  rfl

theorem Paid.operand_acted (P : Paid D f) (n : Nat) (a : Fin (loCount n)) :
    storedOperand D f true n a=(n:F) • (siteStage D f *ᵥ (stateEquiv.symm (lowVec D f n a)).1) := by
  funext s
  obtain ⟨i,rfl⟩ := physicalOrder.surjective s
  have ne : i.val ≠ 13 := Nat.ne_of_lt i.isLt
  change f (D.operand true n a (physicalOrder.symm (physicalOrder i))) =
    (n:F)*(siteStage D f *ᵥ (stateEquiv.symm (lowVec D f n a)).1) (physicalOrder i)
  have vv : ((stateEquiv.symm (lowVec D f n a)).1 ∘ physicalOrder)=
      fun j : Fin 13=>f (D.low n a j) := by
    funext j
    change f (D.low n a (physicalOrder.symm (physicalOrder j)))=f (D.low n a j)
    rw [physicalOrder.symm_apply_apply]
  have op : D.operand true n a i=D.acted n a i := by simp [Symbols.operand,ne]
  rw [physicalOrder.symm_apply_apply,op,siteStage_action,vv]
  exact P.forward n a i

end RKResearch.Certified.SDIRK9Graded
