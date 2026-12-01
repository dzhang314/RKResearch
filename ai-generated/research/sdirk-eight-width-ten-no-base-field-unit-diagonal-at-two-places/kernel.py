from pathlib import Path
import sys
D=Path(__file__).resolve().parent;n='SDIRK8WidthTenNoBaseFieldUnit';p=D.parents[1]/'lean/RKCert/ReviewedNative'/(n+'.lean')
s="""module

public import Init

@[expose] public section
namespace RKCert.Portable.SDIRK8WidthTenNoBaseFieldUnit

theorem centersAreSixths :
    6 * 655361 % 786433 = 1 ∧ 6 * 983041 % 1179649 = 1 := by decide

theorem moduliCoprime : Nat.gcd 786433 1179649 = 1 := by decide

theorem collisionIsTwo : (2 + 2 : Int) = 4 ∧ 2 * 2 = 4 := by decide

theorem highRationalHeight (a b : Int) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : 1179649 ∣ a ∨ 1179649 ∣ b) :
    1179649 ≤ a.natAbs ∨ 1179649 ≤ b.natAbs := by
  rcases h with ⟨k, hk⟩ | ⟨k, hk⟩
  · left
    subst a
    rw [Int.natAbs_mul]
    change 1179649 ≤ 1179649 * k.natAbs
    have q : k.natAbs ≠ 0 := by omega
    omega
  · right
    subst b
    rw [Int.natAbs_mul]
    change 1179649 ≤ 1179649 * k.natAbs
    have q : k.natAbs ≠ 0 := by omega
    omega

end RKCert.Portable.SDIRK8WidthTenNoBaseFieldUnit
"""
for t in ('centersAreSixths','moduliCoprime','collisionIsTwo','highRationalHeight'):s+='#print axioms RKCert.Portable.'+n+'.'+t+'\n'
if '--emit'in sys.argv:p.write_text(s)
else:assert p.read_text()==s
print('kernel source: both rational sixth residues, coprimality, actual double-two centre and rational-height implication')
