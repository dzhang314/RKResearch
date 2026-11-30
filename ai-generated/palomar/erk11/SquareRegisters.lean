module

public import ShortProgram

@[expose] public section

namespace ERK11Square

open Lean.Grind ERKShort

def radix : Nat := 16384

/-- Verify the exact frozen instruction, including earlier operand guards. -/
def wire (k out a b : Nat) : Bool :=
  decide (out < 1304 ∧ a < out ∧ b < out ∧ opcode out = (k*radix+a)*radix+b)

def qwire (out : Nat) (n : Int) (d : Nat) : Bool :=
  let cmd := opcode out
  let ix := cmd / radix % radix
  decide (out < 1304 ∧ cmd / (radix*radix) = 0 ∧ ix < shortQ.size ∧
    shortQ[ix]! = (n,d))

/-- Decode the actual opcode components rather than trusting the register
numbers in the consumer. Both operand bounds come from the checked wire. -/
theorem wire_decode {k o a b : Nat} (h : wire k o a b = true) :
    o<1304 ∧ a<o ∧ b<o ∧ opcode o/(16384*16384)=k ∧
      opcode o/16384%16384=a ∧ opcode o%16384=b := by
  obtain ⟨ho,ha,hb,he⟩ := _root_.of_decide_eq_true h
  refine ⟨ho,ha,hb,?_,?_,?_⟩ <;> rw [he] <;> unfold radix <;> omega

theorem qwire_decode {o : Nat} {n : Int} {d : Nat}
    (h : qwire o n d = true) :
    o<1304 ∧ opcode o/(16384*16384)=0 ∧
      ((opcode o/16384)%16384)<shortQ.size ∧
      shortQ[opcode o/16384%16384]! = (n,d) :=
  _root_.of_decide_eq_true h

/-- The physical semantics may be the real values of the published register
program. This interface only asks for the four relevant true operations. -/
structure SquareSem {K : Type} [CommRing K] (v : Nat→K) (iv : K→K) : Prop where
  plus : ∀ o a b, wire 2 o a b = true → v o=v a+v b
  times : ∀ o a b, wire 4 o a b = true → v o=v a*v b
  negative : ∀ o a, wire 3 o a 0 = true → v o= -v a
  inverse : ∀ o a, wire 5 o a 0 = true → v o=iv (v a)
  qone : ∀ o, qwire o 1 1 = true → v o=1
  qtwo : ∀ o, qwire o 2 1 = true → v o=2

theorem rootOutput : shortOut[7]! = 1303 := by decide +kernel

/-- Literal reciprocal input at the same true clock register as the
repeated sites. Invertibility is a separate consequence of its real guard. -/
theorem complement {K : Type} [CommRing K] {v : Nat→K} {iv : K→K}
    (s : SquareSem v iv) : v 16=1-v 3 := by
  rw [s.plus 16 10 15 (by decide +kernel),
      s.qone 10 (by decide +kernel), s.negative 15 3 (by decide +kernel)]
  grind

theorem signedDifference {K : Type} [CommRing K] {v : Nat→K} {iv : K→K}
    (s : SquareSem v iv) : v 1031=(-v 151)*iv (1-v 3) := by
  rw [s.times 1031 1029 1030 (by decide +kernel),
      s.negative 1029 151 (by decide +kernel),
      s.inverse 1030 16 (by decide +kernel), complement s]

theorem restoredMean {K : Type} [CommRing K] {v : Nat→K} {iv : K→K}
    (s : SquareSem v iv) : v 1032=v 137+v 1031 :=
  s.plus 1032 137 1031 (by decide +kernel)

/-- Exact arithmetic through the actual preconditioning-independent final
numerator. Registers 1103/1113/1121 are the scalar moment and polynomial
values; 1209/1217/1252/1287 will be bound to true cardinal factors separately. -/
theorem rawSquare {K : Type} [CommRing K] {v : Nat→K} {iv : K→K}
    (s : SquareSem v iv) :
    v 1303 =
      (v 1103+2*v 1113*v 1031-2*v 1121*v 1032)*(v 1209*(v 3-v 7))*v 1287
      +(v 6)^2*v 1252*v 1287+(v 1032)^2*(v 1217*(1-v 7))*(v 1209*(v 3-v 7)) := by
  rw [s.plus 1303 1296 1302 (by decide +kernel),
      s.plus 1296 1292 1295 (by decide +kernel),
      s.times 1292 1287 1291 (by decide +kernel),
      s.times 1291 1288 1290 (by decide +kernel),
      s.times 1288 1125 1209 (by decide +kernel),
      s.plus 1125 1116 1124 (by decide +kernel),
      s.plus 1116 1103 1115 (by decide +kernel),
      s.times 1115 1031 1114 (by decide +kernel),
      s.times 1114 13 1113 (by decide +kernel),
      s.negative 1124 1123 (by decide +kernel),
      s.times 1123 1032 1122 (by decide +kernel),
      s.times 1122 13 1121 (by decide +kernel),
      s.qtwo 13 (by decide +kernel),
      s.times 1295 1287 1294 (by decide +kernel),
      s.times 1294 1252 1293 (by decide +kernel),
      s.times 1293 6 6 (by decide +kernel),
      s.times 1302 1290 1301 (by decide +kernel),
      s.times 1301 1209 1300 (by decide +kernel),
      s.times 1300 1298 1299 (by decide +kernel),
      s.times 1298 1217 1297 (by decide +kernel),
      s.times 1297 1032 1032 (by decide +kernel),
      s.plus 1299 10 1289 (by decide +kernel),
      s.qone 10 (by decide +kernel),
      s.plus 1290 3 1289 (by decide +kernel),
      s.negative 1289 7 (by decide +kernel)]
  grind

#print axioms rootOutput
#print axioms complement
#print axioms signedDifference
#print axioms restoredMean
#print axioms rawSquare

end ERK11Square

