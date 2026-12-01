module

public import Init

@[expose] public section
namespace RKCert.Portable.SDIRK8DepthSevenInitialDouble

structure Check where
  p : Int
  g : Int
  c : List Int
  n : List (List Int)
  w : List (List Int)
  z : Int
def dot (x y : List Int) : Int := (x.zipWith (· * ·) y).sum
def holds (d : Check) : Bool := Id.run do
  let ok := (List.range 5).all fun j =>
    (d.w[j]![j]! % d.p != 0) &&
    (d.n[j]!.sum+d.g-d.c[j]!) % d.p == 0 &&
    (List.range j).all fun k =>
      (((List.range (j+1)).map (fun i => d.w[j]![i]! * (d.n[i]![k]?.getD 0))).sum -
        d.w[j-1]![k]!) % d.p == 0
  let twice := (List.range 5).map fun j =>
    2*(d.g*d.c[j]! + dot d.n[j]! d.c) - (d.c[j]!)^2
  return ok && (dot d.w[4]! (twice.map (fun x => x^2)) - 4*d.z)%d.p == 0 && d.z%d.p != 0
def rec0 : Check := ⟨101,17,[17,25,33,76,53],[[],[8],[59,58],[33,10,16],[89,78,4,67]],[[64],[4,8],[40,97,28],[56,73,51,27],[56,28,92,55,20]],90⟩
def rec1 : Check := ⟨103,3,[3,32,61,41,56],[[],[29],[31,27],[14,1,23],[84,94,76,5]],[[44],[15,69],[10,85,14],[71,79,29,23],[37,1,48,81,87]],86⟩
theorem paidSquareControls : holds rec0 = true ∧ holds rec1 = true := by decide
end RKCert.Portable.SDIRK8DepthSevenInitialDouble
