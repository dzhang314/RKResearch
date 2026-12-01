module

public import Init

@[expose] public section
namespace RKCert.Portable.SDIRK8TwoDistinctInteriorDoubletons
/-- A true singleton is needed at each averaging cut. Marked sites need only be monochromatic. -/
def hit (s i : Nat) : Bool := (s &&& (1 <<< i)) != 0
def between (s a b : Nat) : Bool := (List.range 7).any fun k => hit s k && decide (a < k ∧ k < b)
def quartets : List (Nat × Nat × Nat × Nat × Nat) := [(1,2,3,4,388),(1,2,3,5,388),(1,2,3,6,388),(1,2,4,5,516),(1,2,4,6,516),(1,2,5,6,84),(1,3,4,5,47),(1,3,4,6,47),(1,3,5,6,516),(1,4,5,6,388),(2,3,4,5,47),(2,3,4,6,47),(2,3,5,6,516),(2,4,5,6,388),(3,4,5,6,388)]
def cases : List (Nat × Nat) := [(62,62),(94,94),(110,110),(118,118),(122,122),(124,124),(30,62),(30,94),(46,62),(46,110),(78,94),(78,110),(54,62),(54,118),(86,94),(86,118),(102,110),(102,118),(58,62),(58,122),(90,94),(90,122),(106,110),(106,122),(114,118),(114,122),(60,62),(60,124),(92,94),(92,124),(108,110),(108,124),(116,118),(116,124),(120,122),(120,124)]
def survivor (cut mk : Nat) : Nat := quartets.foldl (fun acc (a,b,c,d,f) =>
  if [a,b,c,d].all (hit mk) && between cut a c && between cut b d then acc &&& f else acc) 1023
theorem allTrueCutRoles : cases.length=36 ∧ cases.all (fun (s,m) => survivor s m == 4) = true := by decide
end RKCert.Portable.SDIRK8TwoDistinctInteriorDoubletons
