module

public import Init

/-! True prefix rank, nonzero-feed controls, and an exact univariate Euclidean receipt. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9SecondSlackThirdRank

def dp (a b : List Nat) : Nat := (List.zipWith (·*·) a b).sum
def trM (a : List (List Nat)) : List (List Nat) :=
  (List.range 6).map (fun j => a.map (fun row => row[j]!))
def matProd (a b : List (List Nat)) (p : Nat) : List (List Nat) :=
  a.map (fun row => (trM b).map (fun col => dp row col % p))
def ident : List (List Nat) := (List.range 6).map (fun i => (List.range 6).map (fun j => if i=j then 1 else 0))
def coeff (a b : List Nat) (i : Nat) : Nat :=
  ((List.range (i+1)).map (fun k => a[k]?.getD 0 * (b[i-k]?.getD 0))).sum
theorem physicalPrefix : matProd [[1, 1, 1, 1, 1, 1], [0, 203, 962, 33, 561, 631], [0, 504, 859, 1089, 711, 415], [0, 1131, 628, 1047, 1125, 190], [582, 533, 533, 5, 5, 132], [0, 40, 1026, 165, 479, 719]] [[455, 354, 937, 1138, 255, 413], [1096, 625, 936, 998, 134, 302], [1044, 74, 571, 1160, 238, 860], [825, 1020, 536, 1064, 676, 914], [320, 1022, 134, 936, 523, 940], [913, 394, 375, 519, 500, 60]] 1163 = ident := by decide
theorem sourceGcd : (List.range 16).all (fun i => ((coeff [2, 5, 2, 6, 9, 1, 2, 7, 6] [7, 8, 0, 10, 5, 4, 5, 3] i + coeff [3, 7, 7, 8, 7, 1, 4, 4, 1] [3, 9, 9, 1, 6, 0, 10, 4] i)%11) == (if i=0 then 1 else 0)) = true := by decide
theorem bothLeading : (6 : Nat) ≠ 0 ∧ (1 : Nat) ≠ 0 := by decide
theorem bothFeeds : (2*5*516)%1163 = (508 : Nat) ∧ (9*5*516)%1163 = (1123 : Nat) ∧ 508 ≠ (0 : Nat) ∧ 1123 ≠ (0 : Nat) := by decide
theorem complementary (signed pure ordinary : Nat) (h : signed=7) (hp : pure+signed≤13) (ho : ordinary=6) (hi : ordinary≤pure) : pure=6 := by omega
end RKCert.Portable.SDIRK9SecondSlackThirdRank
end
