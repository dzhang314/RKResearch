module

public import Init

/-! Two complete split quadratics and four actual undivided square readings. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9SecondSlackFourthOnSquare

def hor (cs : List Nat) (x p : Nat) : Nat := cs.foldr (fun h y => (h+x*y)%p) 0
def squareReading (rows : List (Nat × Nat)) (w p : Nat) : Nat :=
  let d₁ := rows.foldl (fun n v => n+v.1*v.2) 0
  let d₂ := rows.foldl (fun n v => n+v.1*v.2*v.2) 0
  (d₁*d₁+w*d₂)%p
theorem split1039 : (207 : Nat) % 1039 ≠ 0 ∧ 223 ≠ (962 : Nat) ∧ hor [22, 948, 207] 223 1039 = 0 ∧ hor [22, 948, 207] 962 1039 = 0 := by decide
theorem square1039_223 : squareReading [(573,520), (954,879), (911,910), (296,910), (850,147), (37,567)] 1037 1039 = 878 ∧ (878 : Nat) ≠ 0 := by decide
theorem square1039_962 : squareReading [(717,520), (205,879), (914,910), (662,910), (311,147), (712,874)] 98 1039 = 972 ∧ (972 : Nat) ≠ 0 := by decide
theorem split1163 : (701 : Nat) % 1163 ≠ 0 ∧ 394 ≠ (554 : Nat) ∧ hor [218, 688, 701] 394 1163 = 0 ∧ hor [218, 688, 701] 554 1163 = 0 := by decide
theorem square1163_394 : squareReading [(506,582), (92,533), (478,5), (584,5), (362,132), (554,747)] 327 1163 = 1074 ∧ (1074 : Nat) ≠ 0 := by decide
theorem square1163_554 : squareReading [(674,582), (48,533), (986,5), (402,5), (252,132), (48,1162)] 493 1163 = 1083 ∧ (1083 : Nat) ≠ 0 := by decide
end RKCert.Portable.SDIRK9SecondSlackFourthOnSquare
end
