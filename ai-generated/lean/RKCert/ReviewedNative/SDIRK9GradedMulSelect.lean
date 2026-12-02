module

public import RKCert.ReviewedNative.SDIRK9GradedRoleProgram
public import RKCert.ReviewedNative.SDIRK9ThirteenPhysicalLayout
public import RKCert.ReviewedNative.QuadraticPairMultiplier
public import RKCert.ReviewedNative.AffineLastMatrix

@[expose] public section

/-! Compare the adjacent-index storage of multiplied entries with the
actual block coordinates. All 196 entries are classified symbolically,
before assigning any field values. -/
namespace RKResearch.Certified.SDIRK9Graded

open SDIRK9ThirteenPhysicalLayout QuadraticPairStage AffineLastMatrix
open scoped Matrix

inductive Entry where | null | operand (h : Nat) | mix (h : Nat) | add (h : Nat)
deriving DecidableEq

def numericEntry (row col : Nat) : Entry :=
  if row=col then if 0<row && first (row-1) then .add (row-1) else .operand row
  else if row=col+1 && first col then .operand row
  else if col=row+1 && first row then .mix row
  else .null

def Entry.symbol (D : Symbols) (v : Bool) (n a : Nat) : Entry→Nat
  | .null => D.nullIdx | .operand i => D.operand v n a i
  | .mix i => D.mixed v n a i | .add i => D.added v n a i

theorem numeric_symbol (D : Symbols) (v : Bool) (n a row col : Nat) :
    (numericEntry row col).symbol D v n a=D.mulEntry v n a row col := by
  unfold numericEntry Symbols.mulEntry
  split <;> (repeat' split) <;> rfl

def pairBase (k : Fin 5) : Nat := (ordinal (.inr (k,false))).val

def physicalEntry : Site→Site→Entry
  | .inl i,.inl j => if i=j then .operand (ordinal (.inl i)) else .null
  | .inr (i,v),.inr (j,w) =>
    if i=j then match v,w with
      | false,false => .operand (pairBase i)
      | false,true => .mix (pairBase i)
      | true,false => .operand (ordinal (.inr (i,true)))
      | true,true => .add (pairBase i)
    else .null
  | _,_ => .null

theorem finite_classes : ∀ i j : Fin 13,numericEntry i j=physicalEntry (site i) (site j) := by
  decide +kernel

theorem finite_edge_classes : (∀ i : Fin 13,numericEntry i 13=.null ∧ numericEntry 13 i=.null) ∧
  numericEntry 13 13=.operand 13 := by decide +kernel

theorem base_successor : ∀ k : Fin 5,(ordinal (.inr (k,true))).val=pairBase k+1 := by decide +kernel

variable {F : Type*} [Field F]

def storedOperand (D : Symbols) (f : Nat→F) (v : Bool) (n a : Nat) (i : Site) : F :=
  f (D.operand v n a (ordinal i))
def mixedAt (D : Symbols) (f : Nat→F) (v : Bool) (n a : Nat) (k : Fin 5) : F :=
  f (D.mixed v n a (pairBase k))
def addedAt (D : Symbols) (f : Nat→F) (v : Bool) (n a : Nat) (k : Fin 5) : F :=
  f (D.added v n a (pairBase k))

theorem physical_symbol (D : Symbols) (f : Nat→F) (hz : f D.nullIdx=0) (v : Bool) (n a : Nat)
    (i j : Site) :
    f ((physicalEntry i j).symbol D v n a)=
      multiplyMatrix (storedOperand D f v n a) (mixedAt D f v n a) (addedAt D f v n a) i j := by
  rcases i with s|⟨d,k⟩ <;> rcases j with t|⟨e,l⟩
  · by_cases eq : s=t
    · subst t; simp [physicalEntry,Entry.symbol,multiplyMatrix,pairedMatrix,storedOperand]
    · simp [physicalEntry,Entry.symbol,multiplyMatrix,pairedMatrix,storedOperand,eq,Ne.symm eq,hz]
  · simp [physicalEntry,Entry.symbol,multiplyMatrix,pairedMatrix,hz]
  · cases k <;> simp [physicalEntry,Entry.symbol,multiplyMatrix,pairedMatrix,hz]
  · by_cases eq : d=e
    · subst e; cases k <;> cases l <;>
        simp [physicalEntry,Entry.symbol,multiplyMatrix,pairedMatrix,storedOperand,mixedAt,addedAt,pairBase]
    · cases k <;> cases l <;>
        simp [physicalEntry,Entry.symbol,multiplyMatrix,pairedMatrix,eq,Ne.symm eq,hz]

end RKResearch.Certified.SDIRK9Graded
