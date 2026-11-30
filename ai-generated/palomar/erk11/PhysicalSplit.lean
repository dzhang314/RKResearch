module

public import PhysicalProgram
public import SquareRegisters

@[expose] public section

namespace ERK11Square

open Lean.Grind

def physWire (k o a b : Nat) : Bool :=
  decide (o < ERKPhysical.nRegs ∧ a < o ∧ b < o ∧
    ERKPhysical.opcode o = (k*radix+a)*radix+b)

theorem physWire_decode {k o a b : Nat} (h : physWire k o a b = true) :
    o<ERKPhysical.nRegs ∧ a<o ∧ b<o ∧ ERKPhysical.opcode o/(16384*16384)=k ∧
      ERKPhysical.opcode o/16384%16384=a ∧ ERKPhysical.opcode o%16384=b := by
  obtain ⟨ho,ha,hb,he⟩ := _root_.of_decide_eq_true h
  have h0 : ERKPhysical.nRegs=5993 := by decide +kernel
  refine ⟨ho,ha,hb,?_,?_,?_⟩ <;> rw [he] <;> unfold radix <;> omega

structure TailSem {K : Type} [CommRing K] (v : Nat→K) (iv : K→K) : Prop where
  plus : ∀ o a b, physWire 2 o a b = true → v o=v a+v b
  times : ∀ o a b, physWire 4 o a b = true → v o=v a*v b
  negative : ∀ o a, physWire 3 o a 0 = true → v o= -v a
  inverse : ∀ o a, physWire 5 o a 0 = true → v o=iv (v a)

theorem ordinaryWeightAddresses :
    ERKPhysical.idsB[12]! = 5597 ∧ ERKPhysical.idsB[13]! = 5601 ∧
      ERKPhysical.idsB[16]! = 5621 := by decide +kernel

/-- Literal address-level check of the repeated signed first-Beta pair.
The common read $v(4937)$ cancels; no equality of the two physical profiles
and no sum identity on the remaining weights is used. -/
theorem signedShiftSplit {K : Type} [CommRing K] {v : Nat→K} {iv : K→K}
    (s : SquareSem v iv) (t : TailSem v iv)
    (hunit : v 3842 * iv (v 3842)=1) :
    v 6*(v 4938-v 4939)= -v 151 := by
  have d : v 3842=v 6*2 := by
    rw [t.times 3842 6 13 (by decide +kernel), s.qtwo 13 (by decide +kernel)]
  calc
    _ = -(v 151*(v 3842*iv (v 3842))) := by
      rw [t.plus 4938 3845 4937 (by decide +kernel),
        t.plus 4939 3844 4937 (by decide +kernel),
        t.negative 3845 3844 (by decide +kernel),
        t.times 3844 151 3843 (by decide +kernel),
        t.inverse 3843 3842 (by decide +kernel), d]
      grind
    _ = _ := by rw [hunit]; grind

#print axioms ordinaryWeightAddresses
#print axioms signedShiftSplit
end ERK11Square

