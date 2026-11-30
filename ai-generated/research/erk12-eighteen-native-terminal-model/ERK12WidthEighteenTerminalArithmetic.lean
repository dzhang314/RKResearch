module
public import Init

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

/-- Ascending integer coefficients of the normalized Lobatto marker X D(X). -/
def unitSixCoeff (i : Fin 7) : Int :=
  match i.val with
  | 0 => 0
  | 1 => -1
  | 2 => 20
  | 3 => -120
  | 4 => 300
  | 5 => -330
  | _ => 132

/-- One common denominator for every ordinary moment used at the
even midpoint. There is no denominator from a hypothetical tableau. -/
def unitSixMomentInt (k : Fin 6) : Int :=
  (List.ofFn fun j : Fin 7 =>
    unitSixCoeff j * Int.ofNat (27720 / (k.val+j.val+1))).sum

theorem unitSixMomentInt_paid (k : Fin 6) : unitSixMomentInt k = 660 :=
  (by decide : ∀ k : Fin 6, unitSixMomentInt k=660) k

theorem unitSixDen_divides (k : Fin 6) (j : Fin 7) :
    (k.val+j.val+1) * (27720 / (k.val+j.val+1))=27720 :=
  (by decide : ∀ (k : Fin 6) (j : Fin 7),
    (k.val+j.val+1) * (27720 / (k.val+j.val+1))=27720) k j

end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
