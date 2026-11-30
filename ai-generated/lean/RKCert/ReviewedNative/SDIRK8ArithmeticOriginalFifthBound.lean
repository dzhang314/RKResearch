module

public import Init
/-! Full fourth-degree slice gives a proper original fifth compatibility condition. -/

@[expose] public section
namespace RKCert.Portable.SDIRK8ArithmeticOriginalFifthBound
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
private def endpoint : List (List Nat) := [[927, 794, 950, 286, 687, 655, 547, 804, 875, 16, 228, 542], [501, 333, 217, 246, 79, 1036, 26, 208, 138, 214, 954], [766, 13, 975, 943, 769, 753, 405, 1122, 920, 677], [568, 363, 871, 87, 326, 1034, 920, 991, 334, 294, 671], [881, 878, 2057, 2154, 3041, 3960, 3922, 5625, 5268, 5632, 6529, 5555, 5057, 3958, 3661, 4233, 2730, 2019, 1154, 954, 892]]
theorem fifthCoprime : cert 11 10 542 954 endpoint = true := by decide
theorem pairBound : 45*50+11*140=3790 := by decide
theorem tableauBound : 3790*2*4*2=60640 := by decide
end RKCert.Portable.SDIRK8ArithmeticOriginalFifthBound
