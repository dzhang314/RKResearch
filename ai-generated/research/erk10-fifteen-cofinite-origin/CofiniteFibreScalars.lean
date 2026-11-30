module

public import Init
/-! Finite square-class and nonzero-guard arithmetic only. -/

@[expose] public section
namespace ERK10CofiniteFibreScalars
def legBits (p : Nat) (row : List Nat) : List Nat :=
  row.map fun x => if x^(p/2)%p=p-1 then 1 else 0
example : legBits 17 [15,8,8,6] = [0,0,0,1] := by decide +kernel
example : legBits 19 [3,5,2,18] = [1,0,1,1] := by decide +kernel
example : legBits 37 [14,22,19,20] = [1,1,1,1] := by decide +kernel
example : legBits 43 [16,34,26,35] = [0,1,1,0] := by decide +kernel
def blind (mask : Nat) (row : List Nat) : Bool :=
  decide ((((List.range 4).map (fun i => ((mask / 2^i)%2)*row[i]!)).sum)%2=0)
def rows : List (List Nat) := [[0,0,0,1],[1,0,1,1],[1,1,1,1],[0,1,1,0]]
example : ((List.range' 1 15).all fun m => !(rows.all (blind m))) = true := by decide +kernel
example : legBits 181 [148,81,88] = [0,0,1] := by decide +kernel
example : legBits 29 [19,23,23] = [1,0,0] := by decide +kernel
example : ([155,52,123,95,104].all fun z => z%167 != 0) = true := by decide +kernel
example : ([75,64,61,53,5].all fun z => z%131 != 0) = true := by decide +kernel
end ERK10CofiniteFibreScalars
