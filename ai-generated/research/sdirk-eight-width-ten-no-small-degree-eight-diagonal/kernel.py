"""A small independent kernel check of signed modular lifting and the complete final integer polynomials."""
from ioexact import *
import sys
n='SDIRK8WidthTenSmallDiagonalPolynomial';dest=D.parents[1]/'lean/RKCert/ReviewedNative'/(n+'.lean')
s="""module

public import Init

@[expose] public section
namespace RKCert.Portable.SDIRK8WidthTenSmallDiagonalPolynomial

def raiseSixth (f : List Int) : List Int :=
  (((f.map fun x => -x) ++ [0]).zipWith (· + ·) (0 :: f.map (6 * ·)))

def powSixth : Nat → List Int
  | 0 => [1]
  | n + 1 => raiseSixth (powSixth n)

def remaining : List (List Int) :=
  [[-1, 6], [1, -12, 36], [-1, 18, -108, 216],
   [1, -24, 216, -864, 1296], [-1, 30, -360, 2160, -6480, 7776]]

theorem remainingAreSixthPowers :
    remaining = ([1, 2, 3, 4, 5] : List Nat).map powSixth := by decide

theorem uniqueBoundedLiftFirst (a b : Int)
    (a0 : -32767 ≤ a) (a1 : a ≤ 32767) (b0 : -32767 ≤ b) (b1 : b ≤ 32767)
    (h : a % 786433 = b % 786433) : a = b := by omega

theorem uniqueBoundedLiftSecond (a b : Int)
    (a0 : -32767 ≤ a) (a1 : a ≤ 32767) (b0 : -32767 ≤ b) (b1 : b ≤ 32767)
    (h : a % 1179649 = b % 1179649) : a = b := by omega

theorem interpolationCounts :
    65536 - 604 > 61722 ∧ 65536 - 364 > 61722 ∧
    270 * 79 + 918 * 43 = 60804 ∧ 270 * 79 + 918 * 44 = 61722 := by decide

end RKCert.Portable.SDIRK8WidthTenSmallDiagonalPolynomial
"""
for t in ('remainingAreSixthPowers','uniqueBoundedLiftFirst','uniqueBoundedLiftSecond','interpolationCounts'):s+='#print axioms RKCert.Portable.'+n+'.'+t+'\n'
if '--emit'in sys.argv:dest.write_text(s)
else:assert dest.read_text()==s
print('kernel source: uniqueness of both signed bounded lifts, exact remaining powers and actual interpolation margins')
