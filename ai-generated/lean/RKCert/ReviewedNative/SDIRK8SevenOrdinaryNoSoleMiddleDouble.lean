module

public import Init

/-! Finite coefficient lemmas for the double-node Cauchy cofactor; sources are not a universal formal RK theorem. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8SevenOrdinaryNoSoleMiddleDouble
def l3 : List Int := [-1,12,-30,20]
def l4 : List Int := [1,-20,90,-140,70]
def table : List (List Int) := [[-3500, 36400, -88200, 58800], [-840, 13300, -39200, 29400], [-420, 7560, -24500, 19600], [-280, 5180, -17640, 14700], [-210, 3920, -13720, 11760], [-168, 3150, -11200, 9800], [-140, 2632, -9450, 8400], [-120, 2260, -8168, 7350], [-105, 1980, -7190, 6532]]
def cf (p : List Int) (k : Nat) : Int := p[k]?.getD 0
def wMono (n k : Nat) : Int := if k<n then (840 / (n-k) : Nat) else 0
def w (p : List Int) (k : Nat) : Int := ((List.range p.length).map (fun j => cf p j * wMono j k)).sum
def fxw (p : List Int) (n k : Nat) : Int :=
 ((List.range (k+1)).map (fun j => cf p j * wMono n (k-j))).sum
def bracket (n k : Nat) : Int := (if n≤k then w l4 (k-n) else 0)-fxw l4 n k
def polyw (p q : List Int) (k : Nat) : Int :=
 ((List.range (k+1)).map (fun i => cf p i * w q (k-i))).sum
theorem cofactorOnAllMonomials : (List.range 9).all (fun n => (List.range 12).all (fun k =>
 bracket n k == cf (table[n]?.getD []) k)) = true := by decide
theorem adjacentConstant : (List.range 8).all (fun k =>
 polyw l3 l4 k - polyw l4 l3 k == (if k=0 then 420 else 0)) = true := by decide
theorem degreeSevenShift : (List.range 8).all (fun n => (List.range 9).all (fun k =>
 wMono (n+1) k - (if k=0 then 0 else wMono n (k-1)) == (if k=0 then (840 / (n+1) : Nat) else 0))) = true := by decide
end RKCert.Portable.SDIRK8SevenOrdinaryNoSoleMiddleDouble
end
