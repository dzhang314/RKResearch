module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.FifthHead

def chooseMask (roots : List Nat) (m : Nat) : List Nat :=
  (List.range roots.length).filterMap (fun i =>
    if (m / 2^i) % 2 = 1 then roots[i]? else none)

def mulRoot (p r : Nat) (cs : List Nat) : List Nat :=
  (List.range (cs.length+1)).map (fun j =>
     let top := if j=0 then 0 else cs[j-1]?.getD 0
     (top + (p-r)*cs[j]?.getD 0)%p)

def clearPrimitive (p u k : Nat) (cs : List Nat) : Nat :=
  ((List.range cs.length).foldl (fun acc i =>
     (acc + (cs[i]?.getD 0)*(60/(i+k+1))*u^(i+k+1))%p) 0)

def result (p : Nat) (roots : List Nat) : Nat × Nat × Nat :=
  (List.range (2^roots.length)).foldl (fun acc m =>
    let S := chooseMask roots m
    if S.length=4 then
      let cs := S.foldl (fun l r => mulRoot p r l) [1]
      (roots.filter (fun u => !S.contains u)).foldl (fun (n,a,b) u =>
        (n+1,(a*clearPrimitive p u 0 cs)%p,(b*clearPrimitive p u 1 cs)%p)) acc
    else acc) (0,1,1)

set_option maxRecDepth 20000 in
theorem gauss643 : result 643 [69,101,265,322,379,543,575]=(105,84,246) := by decide

set_option maxRecDepth 20000 in
theorem gauss673 : result 673 [122,129,309,337,365,545,552]=(105,509,407) := by decide

end RKResearch.DIRK14.FifthHead

#print axioms RKResearch.DIRK14.FifthHead.gauss643
#print axioms RKResearch.DIRK14.FifthHead.gauss673

