module

public import Init

@[expose] public section

namespace RKCert.ReviewedNative.ERK10HeadMobiusScalars

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def projective (p : Nat) (i : Fin (p+1)) : Int × Int :=
  if i.val = p then (1,0) else (i.val,1)

theorem vZeroRootless2 : ∀ i : Fin 3,
    let (a,b) := projective 2 i
    (75*a^3-108*a^2*b+45*a*b^2-5*b^3) % 2 ≠ 0 := by decide +kernel

theorem lFourRootless5 : ∀ i : Fin 6,
    let (a,b) := projective 5 i
    (42*a^4-84*a^3*b+56*a^2*b^2-14*a*b^3+b^4) % 5 ≠ 0 := by decide +kernel

theorem rankZeroNinthRootless11 : ∀ i : Fin 12,
    let (a,b) := projective 11 i
    (84000*a^9-330960*a^8*b+569100*a^7*b^2-559702*a^6*b^3+
      346392*a^5*b^4-139725*a^4*b^5+36720*a^3*b^6-6072*a^2*b^7+
      576*a*b^8-24*b^9) % 11 ≠ 0 := by decide +kernel

/-- An inner square at a primitive projective tau forces the other
discriminant numerator to be a 3-adic unit. -/
theorem reflectedSquareGate :
    ∀ i : Fin 4,
      let (a,b) := projective 3 i
      (49*a^2-36*a*b+4*b^2) % 3 ≠ 2 →
      (611675*a^4-855600*a^3*b+347240*a^2*b^2-33600*a*b^3+944*b^4) % 3 = 2 := by
  decide +kernel

theorem secondHostFactorIntegralA :
    ∀ x : Fin 3,
      (150*x.val^4-300*(x.val:Int)^3+203*x.val^2-53*x.val+4:Int) % 3 ≠ 0 := by
  decide +kernel

theorem secondHostFactorPole :
    ∀ u : Fin 27, u.val % 3 = 0 →
      let x : Int := u.val
      (450-900*x+609*x^2-159*x^3+12*x^4) % 27 = 18 ∧
      (-540+1080*x-735*x^2+195*x^3-15*x^4) % 27 = 0 ∧
      (30-60*x+42*x^2-12*x^3+x^4) % 9 = 3 := by
  decide +kernel

#print axioms vZeroRootless2
#print axioms lFourRootless5
#print axioms rankZeroNinthRootless11
#print axioms reflectedSquareGate
#print axioms secondHostFactorIntegralA
#print axioms secondHostFactorPole

end RKCert.ReviewedNative.ERK10HeadMobiusScalars

namespace RKCert.ReviewedNative.ERK10CenterThirteenScalars
private def cPoly : List (List Nat) := [[881, 40, 555, 2086], [1159, 349, 911, 1292], [848, 415, 2000, 77], [834, 1923, 2025, 599], [401, 270, 1246, 1118]]
private def hPoly : List (List Nat) := [[0, 729, 21, 512, 75], [0, 1429, 2063, 1276, 1132], [367, 1713, 1112, 1347, 1582], [1064, 486, 1991, 1121, 1654], [412, 827, 825, 360, 2100]]
private def tPoly : List (List Nat) := [[1030], [2127], [152], [318], [1806]]
private def iPoly : List (List Nat) := [[4, 2161, 49]]

private def ev (cs : List (List Nat)) (r t : Nat) : Nat :=
  (cs.zipIdx.foldl (fun a (row,i) => row.zipIdx.foldl
      (fun b (v,j) => b+v*r^i*t^j) a) 0) % 2197

private def dt13 (cs : List (List Nat)) (r t : Nat) : Nat :=
  (cs.zipIdx.foldl (fun a (row,i) => row.zipIdx.foldl
      (fun b (v,j) => if j=0 then b else b+v*j*r^i*t^(j-1)) a) 0) % 13

theorem admittedThirteenCell :
    ev cPoly 467 1301 = 0 ∧ ev hPoly 467 1301 = 1521 ∧
      ev tPoly 467 1301 = 1258 ∧ ev iPoly 467 1301 = 4 ∧
      dt13 cPoly 467 1301 = 11 := by decide +kernel

theorem rationalHostNormalizes :
    (466*467 : Nat) % 2197 = 119 := by decide +kernel

#print axioms admittedThirteenCell
#print axioms rationalHostNormalizes
end RKCert.ReviewedNative.ERK10CenterThirteenScalars
