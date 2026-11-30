module

public import Init
/-! Proper exceptional loci on the removed arithmetic terminal components. -/

@[expose] public section
namespace RKCert.Portable.SDIRK8ArithmeticGenuineTerminalCurve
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
private def pairAData : List (List Nat) := [[1090, 1008, 204, 448], [281, 427, 101], [101, 332], [235, 78, 1076], [156, 519, 633, 514, 228]]
theorem pairA : cert 3 2 448 101 pairAData = true := by decide
private def pairBData : List (List Nat) := [[630, 1069, 331, 161], [47, 573, 145], [196, 193], [1000, 485, 1086], [151, 821, 660, 698, 167]]
theorem pairB : cert 3 2 161 145 pairBData = true := by decide
private def zeroRatioData : List (List Nat) := [[1009, 292, 245, 427], [903, 993, 474], [429, 296], [7, 283, 567], [389, 608, 875, 844, 350]]
theorem zeroRatio : cert 3 2 427 474 zeroRatioData = true := by decide
private def terminalRankData : List (List Nat) := [[739, 552, 266, 1036, 497], [484, 117, 915, 1079], [16, 165, 678], [785, 865, 485, 1004], [347, 568, 1462, 2317, 1642, 1972, 1258]]
theorem terminalRank : cert 4 3 497 1079 terminalRankData = true := by decide
theorem componentPairBound : 45*250+11*430=15980 := by decide
theorem componentTableauBound : 15980*2*4*2=255680 := by decide
end RKCert.Portable.SDIRK8ArithmeticGenuineTerminalCurve
