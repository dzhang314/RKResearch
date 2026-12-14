module

public import AuditSlot9Horner

@[expose] public section

/-! Fixed reflections 7 and 8 use the four existing cubic taps. No
quotients, residues, or copies of the selector are stored. -/
namespace RKResearch.Certified.IntegerPolyRootReplay.FixedCubic

open PackedResidueProduct (pack unpack)
open ScaledResidueChain (Value)
open Slot9Horner (P taps g)

def clock (j : Int) : Value := ⟨Slot9Horner.clock.content, [-j, 1]⟩
def block (j : Int) := ScaledHornerObservation.expr (clock j).residue taps

/-- Candidate digits only: the two exact guards below establish soundness
independently of the guess, including the division by the local content. -/
def guess (j k : Int) : ZP × ZP :=
  let m := pack 1280 P
  let n := PackedExprObservation.readPacked 1280 (block j)
  let q := (n + m/2)/m
  (unpack 1280 3 q, unpack 1280 28 ((n-m*q)/k))

def out (j k : Int) : Value := ⟨g*k, (guess j k).2⟩
def Paid (j k : Int) : Prop :=
  PackedExprObservation.check 1280 P (block j) (guess j k).1 (out j k).residue k

theorem paid7 : Paid 91 274625 := by constructor <;> decide +kernel
theorem paid8 : Paid 52 140608 := by constructor <;> decide +kernel

#print axioms paid7
#print axioms paid8
end RKResearch.Certified.IntegerPolyRootReplay.FixedCubic
