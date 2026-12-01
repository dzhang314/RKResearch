from pathlib import Path
import sys
D=Path(__file__).resolve().parent;n='SDIRK8WidthTenNoNegativeValuation';p=D.parents[1]/'lean/RKCert/ReviewedNative'/(n+'.lean')
s="""module

public import Init

@[expose] public section
namespace RKCert.Portable.SDIRK8WidthTenNoNegativeValuation

theorem supportMultiplicity : 12 * (5 + 2*2 + 3*2) +
    3 * (1+14) + 3*15 = 270 := by decide

theorem firstNonzeroPOrders : ([12,2,16,16,16,16] : List Nat).max? = some 16 := by decide

theorem rationalSlopeDenominators : Nat.gcd 786433 (2*3*4*5*8*22*262) = 1 := by decide

end RKCert.Portable.SDIRK8WidthTenNoNegativeValuation
"""
for t in ('supportMultiplicity','firstNonzeroPOrders','rationalSlopeDenominators'):s+='#print axioms RKCert.Portable.'+n+'.'+t+'\n'
if '--emit'in sys.argv:p.write_text(s)
else:assert p.read_text()==s
print('kernel source: six boundary multiplicities, nonzero P starting orders and explicit small unit slope denominators')
