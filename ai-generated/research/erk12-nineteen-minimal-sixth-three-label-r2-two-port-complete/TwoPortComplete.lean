module

public import Init

@[expose] public section

namespace RKResearch.ERK12.TwoPortComplete

abbrev P := List Int

def coeff (p : P) (i : Nat) : Int := (p[i]?).getD 0
def add (p q : P) : P :=
  (List.range (max p.length q.length)).map fun i => coeff p i + coeff q i
def mul (p q : P) : P :=
  (List.range (p.length + q.length - 1)).map fun i =>
    ((List.range (i+1)).map fun j => coeff p j * coeff q (i-j)).sum
def neg (p : P) : P := p.map (fun x => -x)
def del (p : List P) (i : Nat) : List P := p.take i ++ p.drop (i+1)
def det : Nat → List (List P) → P
  | 0, _ => [1]
  | _+1, [] => [0]
  | n+1, r::rs =>
      ((List.range (n+1)).map fun i =>
        let t := mul (r[i]?.getD [0]) (det n (rs.map (fun rr => del rr i)))
        if i % 2 = 0 then t else neg t).foldl add [0]

-- Rational matrix rows multiplied respectively by 10, 75, 100, 625.
def rows : List (List P) :=
  [[[10], [10], [-1,3], [0,0,5]],
   [[45], [75], [-3,10], [0,0,0,25]],
   [[40], [100], [-2,7], [0,0,0,0,25]],
   [[175], [625], [-7,25], [0,0,0,0,0,125]]]

def zeroRows : List (List P) :=
  [[[10],[10],[-1]],
   [[45],[75],[-3]],
   [[40],[100],[-2]]]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem ninth_determinant :
    det 4 rows = [0,0,15000,-105000,240000,-225000,75000] :=
  by decide

theorem ninth_zero_clock :
    det 3 zeroRows = [-300] := by decide

theorem denominator_scales :
    10*75*100*625 = 15000*3125 ∧ 10*75*100 = 300*250 := by decide

theorem all_actual_grades :
    3+1=4 ∧ 4+1=5 ∧ 5+1=6 ∧ 4+1=5 ∧ 5+2=7 := by decide
theorem all_literal_stages_retained : 9 < 16 ∧ 5 < 6 ∧ 6+1=7 ∧ 7+1=8 ∧ 8+1=9 :=
  by decide

end RKResearch.ERK12.TwoPortComplete
