module

public import Init

@[expose] public section

namespace RKCert.ScaledFour
private def coeff (p q : List Nat) (k : Nat) : Nat :=
  ((List.range (k + 1)).foldl
      (fun s j => s + p[j]?.getD 0 * q[k-j]?.getD 0) 0) % 101
private def scale : List Nat := [98,2,67,32,17,6,15]
private def checks (a r b : List Nat) : Bool :=
  (List.range 11).all fun k =>
    (coeff scale a k + coeff r b k) % 101 == if k == 0 then 1 else 0

theorem monicMinor : checks [95,0,76,91,42] [45,73,59,77,4,16] [49,33,87,26,95,49] = true := by rfl
theorem constantMinor : checks [1,93,79,38,22] [92,26,21,38,95,45] [22,44,68,94,53,60] = true := by rfl
theorem endpoint : checks [43,13,17,54,60] [35,93,85,34,54,56] [47,70,54,68,50,20] = true := by rfl
end RKCert.ScaledFour

#print axioms RKCert.ScaledFour.monicMinor
#print axioms RKCert.ScaledFour.constantMinor
#print axioms RKCert.ScaledFour.endpoint
