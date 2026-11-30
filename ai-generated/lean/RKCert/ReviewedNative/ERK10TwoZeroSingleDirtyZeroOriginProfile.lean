module

public import Init

/-! Full twelve-mark prime-split scalar gate, including the monic quintic guard. -/

@[expose] public section
namespace RKResearch.ERK10TwoZeroSingleDirtyZeroOriginProfile
set_option maxRecDepth 20000
private def factor (m a : Nat) (l : List Nat) : List Nat :=
  (0::l).zipWith (fun v w => (v+m-(a*w)%m)%m) (l++[0])
private def productPoly (m : Nat) (q : List Nat) : List Nat :=
  q.foldl (fun p a => factor m a p) [1]
private def prim (m x : Nat) (q : List Nat) : Nat :=
  (q.zipIdx.foldl (fun n aj => (n+aj.1*(x^(aj.2+1)%m)*((aj.2+1)^(m-2)%m))%m) 0)
private def evalOrbit (m : Nat) (q : List Nat) : Nat × Nat :=
  let H := productPoly m (0::q)
  q.foldl (fun v x => q.foldl (fun u z =>
    if x == z then u else
      let R := productPoly m (0::q.filter (fun a => a != x && a != z))
      let P := factor m x R
      let b := (prim m x P * prim m z H + m - (prim m z P * prim m x H)%m)%m
      (u.1+1,(u.2*b)%m)) v) (0,1)
private def split (m : Nat) (q : List Nat) : List Nat :=
  (productPoly m (0::q)).map (fun a => 42*a%m)
theorem split227 : split 227 [24,51,177,204] = [0,1,213,56,143,42] := by rfl
theorem split251 : split 251 [15,94,158,237] = [0,1,237,56,167,42] := by rfl
theorem mark227 : evalOrbit 227 [24,51,177,204] = (12,180) := by rfl
theorem mark251 : evalOrbit 251 [15,94,158,237] = (12,104) := by rfl
end RKResearch.ERK10TwoZeroSingleDirtyZeroOriginProfile
#print axioms RKResearch.ERK10TwoZeroSingleDirtyZeroOriginProfile.split227
#print axioms RKResearch.ERK10TwoZeroSingleDirtyZeroOriginProfile.split251
#print axioms RKResearch.ERK10TwoZeroSingleDirtyZeroOriginProfile.mark227
#print axioms RKResearch.ERK10TwoZeroSingleDirtyZeroOriginProfile.mark251
