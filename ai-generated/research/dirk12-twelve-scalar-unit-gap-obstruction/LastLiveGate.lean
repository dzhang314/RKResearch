module

public import Init

/-! The rational all-live survivor's third nonterminal reverse row.
The exhaustive S-unit and rooted-profile arguments are separate. -/

@[expose] public section
namespace RKCert.ReviewedNative.DIRK12UnitSeparatedLiveGate

/-- The first two live survivors already fail at their second nonterminal
row. These are their positive-power equations over the rational fraction
field, cleared and divided by common integer content there. -/
theorem firstCase {R : Type u} [Lean.Grind.CommRing R] (a b : R)
    (h1 : -763363328*a + 253125000*b = -31640625)
    (h2 : 1526726656*a - 1012500000*b = 94921875) :
    1526726656*a = 31640625 := by
  calc
    1526726656*a =
      -(4*(-763363328*a+253125000*b)+(1526726656*a-1012500000*b)) := by grind
    _ = 31640625 := by rw [h1,h2]; grind

theorem secondCase {R : Type u} [Lean.Grind.CommRing R] (a b : R)
    (h1 : -38556*a + 286*b = -143) (h2 : 77112*a - 1144*b = 429) :
    77112*a = 143 := by
  calc
    77112*a = -(4*(-38556*a+286*b)+(77112*a-1144*b)) := by grind
    _ = 143 := by rw [h1,h2]; grind

theorem outsideFactors : 13 ∣ (1526726656 : Nat) ∧ ¬ 13 ∣ (31640625 : Nat) ∧
    17 ∣ (77112 : Nat) ∧ ¬ 17 ∣ (143 : Nat) ∧ 13 ∣ (208 : Nat) ∧
    ¬ 13 ∣ (35 : Nat) ∧ ¬ 13 ∣ (479001600 : Nat) ∧ ¬ 17 ∣ (479001600 : Nat) := by decide

/-- The three positive-power equations of the third ordinary row, after
clearing denominators. In their 12,20,1 combination the two unwanted taps
cancel. No coordinate or integer is divided out in this identity. -/
theorem forcedTap {R : Type u} [Lean.Grind.CommRing R] (a b c : R)
    (h1 : -660*a - 52*b + 336*c = -63)
    (h2 : 660*a + 104*b - 504*c = 77)
    (h3 : -5280*a - 1664*b + 6048*c = -819) :
    208*b = 35 := by
  calc
    208*b = -(12*(-660*a-52*b+336*c) + 20*(660*a+104*b-504*c) +
      (-5280*a-1664*b+6048*c)) := by grind
    _ = 35 := by rw [h1,h2,h3]; grind

theorem impossibleAtThirteen {R : Type u} [Lean.Grind.CommRing R]
    (h13 : (13 : R) = 0) (h10 : (1 : R) ≠ 0) (b : R) :
    ¬ (208*b = 35) := by
  intro h
  have h208 : (208 : R) = 0 := by
    calc
      (208 : R) = 16*(13 : R) := by grind
      _ = 0 := by rw [h13]; grind
  have h35 : (35 : R) = 0 := by rw [← h, h208]; grind
  have h1 : (1 : R) = 0 := by
    calc
      (1 : R) = 3*(35 : R)-8*(13 : R) := by grind
      _ = 0 := by rw [h35,h13]; grind
  exact h10 h1

/-- Independent finite-fiber certificate from the unrescaled power rows.
The middle coefficient, at y=-1/2, vanishes from all three equations. -/
theorem finiteRows :
    ∀ a c : Fin 13, ¬ (12*a+5*c=8 ∧ 10*a+3*c=12 ∧ 4*a+7*c=0) := by decide

#print axioms firstCase
#print axioms secondCase
#print axioms outsideFactors
#print axioms forcedTap
#print axioms impossibleAtThirteen
#print axioms finiteRows
end RKCert.ReviewedNative.DIRK12UnitSeparatedLiveGate
