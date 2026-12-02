from pathlib import Path
import sys
from certify import proofs
name='SDIRK9ThirdSingletonOppositeRank'
def main():
 s='''module

public import Init

/-! Exact coefficientwise normalized seven-edge one-mark identities; the physical rank argument is separate. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdSingletonOppositeRank
def sumCoeffs (xs ys : List Int) : List Int := List.zipWith (· + ·) xs ys
''';cs=proofs()
 for j,c,v in cs:
  a,b,d=v;s+=f'theorem mark{j} : sumCoeffs {b} {d} = {a} := by decide\n'
 s+='theorem dimension : 13 - 7 = 6 ∧ 6-4 = 2 := by decide\nend RKCert.Portable.'+name+'\nend\n'
 dest=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative'/(name+'.lean')
 if '--emit'in sys.argv:dest.write_text(s)
 else:assert dest.read_text()==s
 print('four complete degree-eight coefficient list identities and elementary complementary-rank count')
if __name__=='__main__':main()
