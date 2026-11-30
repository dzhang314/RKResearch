module

public import Init

/-! Coefficients for the seven-site true double discrepancy, inverse Hilbert kernel and non-Gauss obstruction. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8SevenOrdinaryDoubleKernel
def coeff (p : List Int) (i : Nat) : Int := p[i]?.getD 0
def kern : List (List Int) := [[16, -120, 240, -140], [-120, 1200, -2700, 1680], [240, -2700, 6480, -4200], [-140, 1680, -4200, 2800]]
def lk (i j : Nat) : Int := coeff (kern[i]?.getD []) j
def l3 : List Int := [-1, 12, -30, 20]
def l4 : List Int := [1, -20, 90, -140, 70]
def a3 : List Int := [-25, 260, -630, 420]
def a4 : List Int := [-22, 120, -120]
def moment (p : List Int) (j m : Nat) : Int :=
  ((List.range p.length).map (fun k => (m / (j+k+1) : Nat) * coeff p k)).sum
def christoffel : Bool := (List.range 5).all (fun i => (List.range 5).all (fun j =>
  (if i=0 then 0 else lk (i-1) j) - (if j=0 then 0 else lk i (j-1)) ==
    2*(coeff l4 i * coeff l3 j-coeff l3 i * coeff l4 j)))
def hilbert : Bool := (List.range 4).all (fun i => (List.range 4).all (fun j =>
  ((List.range 4).map (fun k => (420 / (i+k+1) : Nat) * lk k j)).sum == (if i=j then 420 else 0)))
def conv (p q : List Int) (i : Nat) : Int := ((List.range (i+1)).map (fun k => coeff p k * coeff q (i-k))).sum
def bezout : Bool := (List.range 7).all (fun i =>
  conv l3 a3 i + conv l4 a4 i == (if i=0 then 3 else 0))
theorem christoffelDarboux : christoffel = true := by decide
theorem inverseHilbert : hilbert = true := by decide
theorem consecutiveCoprime : bezout = true := by decide
theorem cubicMoments : (List.range 4).map (fun j => moment l3 j 420) = [0,0,0,3] := by decide
theorem quarticMoments : (List.range 5).map (fun j => moment l4 j 2520) = [0,0,0,0,4] := by decide
end RKCert.Portable.SDIRK8SevenOrdinaryDoubleKernel
end
