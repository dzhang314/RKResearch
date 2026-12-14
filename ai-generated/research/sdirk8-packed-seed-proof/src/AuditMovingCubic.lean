module

public import MovingScales
public import AuditSlot9Horner
public import IntegerPolyExprGridObservation
public import RKCert.ReviewedNative.SDIRK8ACWordWitnessIntegerGuard

@[expose] public section

/-! Three moving clocks, one checked grid and four existing cubic taps.
The reverse probes only guess untrusted quotient and remainder digits. -/
namespace RKResearch.Certified.IntegerPolyRootReplay.MovingCubic

open ExprGridObservation
open ScaledResidueChain (Value)
open ScaledHornerObservation (Tap expr scalesOK scalesDecide)
open SDIRK8ACWordWitness.IntegerGuard (atClock)
open Slot9Horner (P)

def clock (i : Nat) (s : Int) : Value := ⟨s,(atClock i).map (· / s)⟩

def tap (j : Fin 4) : Value := (Slot9Horner.taps[j.val]'j.isLt).1
def g (s : Int) := (tap 3).content * s^3
def normalized (s : Int) (j : Fin 4) : Tap :=
  (tap j, (tap j).content * s^j.val / g s)
def taps (s : Int) := [normalized s 0, normalized s 1, normalized s 2, normalized s 3]
def block (i : Nat) (s : Int) := expr (clock i s).residue (taps s)

-- Sample z^108 * block(1/z) without fractions.
def probe (i : Nat) (s z : Int) : Int :=
  let t := eval (clock i s).residue.reverse z
  let c := fun j : Fin 4 =>
    (normalized s j).2 * eval (tap j).residue.reverse z
  let h := z^27
  c 0*h^3 + t*(c 1*h^2 + t*(c 2*h + t*c 3))

def B : Int := 1 <<< 544

/-- Six equally spaced probes. Their alternating binomial sum agrees with
the constant term modulo B^6. Subtract that digit times the reversed monic
selector, deflate, then switch to divisor 1 for the last 28 digits. -/
def peel (p : Int → Int) : Nat → (Int → Int) → ZP → ZP
  | 0, _, cs => cs
  | n+1, f, cs =>
    let v := 6*f 1 - 15*f 2 + 20*f 3 - 15*f 4 + 6*f 5 - f 6
    let a := v - (((v + ((1 : Int) <<< 3263)) >>> 3264) <<< 3264)
    let next := fun j => (f j - a*(if n < 28 then 1 else p j))/(j*B)
    peel p n next (a::cs)

def digits (i : Nat) (s : Int) : ZP :=
  peel (fun j => eval P.reverse (j*B)) 109 (fun j => probe i s (j*B)) []

def quotient (i : Nat) (s : Int) : ZP := (digits i s).drop 28
def out (i : Nat) (s k : Int) : Value := ⟨g s*k,((digits i s).take 28).map (· / k)⟩

def gate (i : Nat) (s k : Int) :=
  residual P (block i s) (quotient i s) (out i s k).residue k

def part (j : Int) (n : Nat := 18) : ZP :=
  (List.range n).map (fun a => j + Int.ofNat a)
def grid : ZP := part (-54) ++ part (-36) ++ part (-18) ++ part 0 ++ part 18 ++ part 36 19

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem distinct : grid.Nodup := by decide +kernel

def Paid (i : Nat) (s k : Int) : Prop :=
  scale s (clock i s).residue = atClock i ∧ scalesOK s (g s) 0 (taps s) ∧
  budget (gate i s k) ≤ grid.length ∧ check (gate i s k) grid = true

theorem eval_of_paid {K : Type*} [CommRing K] {y : K} (root : eval P y = 0)
    {i : Nat} {s k : Int} (paid : Paid i s k) :
    (out i s k).read y = ScaledHornerObservation.read (eval (atClock i) y) y Slot9Horner.taps := by
  obtain ⟨hc, hs, hb, hp⟩ := paid
  have h := ScaledHornerObservation.eval_of_observation (clock i s) (out i s k)
    (g s) k y (taps s) hs rfl
    (eval_at_root root distinct hb hp)
  have ht : (clock i s).read y = eval (atClock i) y := congrArg (fun f => eval f y) hc
  rw [ht] at h
  exact h

def Hit (i : Nat) (s k j : Int) (n : Nat := 18) : Prop :=
  check (gate i s k) (part j n) = true

theorem pay (i : Nat) (s k : Int) (hc : scale s (clock i s).residue = atClock i)
    (hs : scalesOK s (g s) 0 (taps s)) (hb : budget (gate i s k) ≤ grid.length)
    (a : Hit i s k (-54)) (b : Hit i s k (-36)) (c : Hit i s k (-18))
    (d : Hit i s k 0) (e : Hit i s k 18) (f : Hit i s k 36 19) : Paid i s k := by
  unfold Hit at a b c d e f
  exact ⟨hc, hs, hb, by simp only [grid, check_append, a, b, c, d, e, f]; rfl⟩

theorem scales4 : scalesOK s4 (g s4) 0 (taps s4) :=
  @of_decide_eq_true _ (scalesDecide s4 (g s4) 0 (taps s4)) rfl

theorem scales6 : scalesOK s6 (g s6) 0 (taps s6) :=
  @of_decide_eq_true _ (scalesDecide s6 (g s6) 0 (taps s6)) rfl

private theorem hit4a : Hit 4 s4 k4 (-54) := by unfold Hit; decide +kernel
private theorem hit4b : Hit 4 s4 k4 (-36) := by unfold Hit; decide +kernel
private theorem hit4c : Hit 4 s4 k4 (-18) := by unfold Hit; decide +kernel
private theorem hit4d : Hit 4 s4 k4 0 := by unfold Hit; decide +kernel
private theorem hit4e : Hit 4 s4 k4 18 := by unfold Hit; decide +kernel
private theorem hit4f : Hit 4 s4 k4 36 19 := by unfold Hit; decide +kernel
theorem paid4 : Paid 4 s4 k4 := pay 4 s4 k4 (by decide +kernel) scales4 (by decide +kernel)
  hit4a hit4b hit4c hit4d hit4e hit4f

private theorem hit5a : Hit 5 s4 k4 (-54) := by unfold Hit; decide +kernel
private theorem hit5b : Hit 5 s4 k4 (-36) := by unfold Hit; decide +kernel
private theorem hit5c : Hit 5 s4 k4 (-18) := by unfold Hit; decide +kernel
private theorem hit5d : Hit 5 s4 k4 0 := by unfold Hit; decide +kernel
private theorem hit5e : Hit 5 s4 k4 18 := by unfold Hit; decide +kernel
private theorem hit5f : Hit 5 s4 k4 36 19 := by unfold Hit; decide +kernel
theorem paid5 : Paid 5 s4 k4 := pay 5 s4 k4 (by decide +kernel) scales4 (by decide +kernel)
  hit5a hit5b hit5c hit5d hit5e hit5f

private theorem hit6a : Hit 6 s6 k6 (-54) := by unfold Hit; decide +kernel
private theorem hit6b : Hit 6 s6 k6 (-36) := by unfold Hit; decide +kernel
private theorem hit6c : Hit 6 s6 k6 (-18) := by unfold Hit; decide +kernel
private theorem hit6d : Hit 6 s6 k6 0 := by unfold Hit; decide +kernel
private theorem hit6e : Hit 6 s6 k6 18 := by unfold Hit; decide +kernel
private theorem hit6f : Hit 6 s6 k6 36 19 := by unfold Hit; decide +kernel
theorem paid6 : Paid 6 s6 k6 := pay 6 s6 k6 (by decide +kernel) scales6 (by decide +kernel)
  hit6a hit6b hit6c hit6d hit6e hit6f

#print axioms eval_of_paid
#print axioms paid4
#print axioms paid5
#print axioms paid6
end RKResearch.Certified.IntegerPolyRootReplay.MovingCubic
