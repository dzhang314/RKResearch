module

public import Init
/-! Stock-Lean reduced monic-weight resultant certificate and diagonal real brackets. -/

@[expose] public section
namespace RKCert.Portable.SDIRK8ArithmeticCubicFifthClosed
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
private def radix : Nat := 2^32
private def enc (xs : List Nat) : Nat := xs.foldr (fun x a => x+radix*a) 0
private def get (v : List Nat) (i : Nat) : Nat := v[i]?.getD 0
private def cert (n m a0 b0 : Nat) (d : List (List Nat)) : Bool :=
  match d with
  | [f,q,a,b,h] =>
    f.length == n+1 && get f n == a0 && q.length == m+1 && get q m == b0 &&
    a.length ≤ m && b.length ≤ n && h.length ≤ n+m &&
    [f,q,a,b].all (fun z => z.all (fun i => decide (i<1129))) &&
    h.all (fun i => decide (1129*i+1<radix)) &&
    decide ((n+m+2)*1128^2<radix) &&
    enc f * enc a + enc q * enc b == 1+1129*enc h
  | _ => false
private def fiberData : List (List Nat) := [[170, 892, 501, 922, 834, 335, 428, 598, 788, 939, 764, 807, 403], [819, 670, 926, 251, 436, 866, 630, 598, 783, 349, 529, 919, 458], [777, 518, 119, 1083, 37, 345, 572, 565, 430, 595, 738, 782], [1078, 239, 579, 83, 1073, 240, 616, 816, 657, 314, 694, 505], [899, 1505, 2218, 1961, 3683, 3199, 4292, 4737, 5452, 6086, 6841, 7712, 7933, 6389, 6077, 5793, 4812, 4426, 4391, 3649, 2732, 2198, 1515, 484]]
theorem monicFiber : cert 12 12 403 458 fiberData = true := by decide
private def hom (a : List Int) (x : Int) : Int :=
  (a.zipIdx).foldl (fun v t => v+t.1*x^t.2*(1000:Int)^(a.length-1-t.2)) 0
private def brackets (a js : List Int) : Bool :=
  js.all (fun i => decide (hom a i * hom a (i+1)<0))
private def diagonal : List Int := [-7,160,7120,-276000,3015840,-13036800,23385600,-16934400,2822400]
theorem fourStrictBrackets : brackets diagonal [-26,112,231,4314] = true := by decide
end RKCert.Portable.SDIRK8ArithmeticCubicFifthClosed
