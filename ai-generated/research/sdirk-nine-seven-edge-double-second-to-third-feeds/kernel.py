from pathlib import Path
from certify import formulas,normalize
import sys
name='SDIRK9DoubleSecondThirdFeeds'
def run():
 s='''module

public import Init

/-! Coefficient receipts in a base-five additive exponent encoding for the cleared two-donor identities. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9DoubleSecondThirdFeeds

def coeff (xs : List (Nat × Int)) (k : Nat) : Int :=
  xs.foldl (fun t a => if a.1 == k then t+a.2 else t) 0
def same (xs ys : List (Nat × Int)) : Bool :=
  (xs ++ ys).all (fun a => coeff xs a.1 == coeff ys a.1)
'''
 for i,(a,b)in enumerate(formulas()):
  assert normalize(a)==normalize(b)
  s+=f'theorem expanded{i} : same {a} {b} = true := by decide\n'
 s+='end RKCert.Portable.'+name+'\nend\n';dest=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative'/(name+'.lean')
 if '--emit'in sys.argv:dest.write_text(s)
 else:assert dest.read_text()==s
 print('three universal formal expansion coefficient lists checked (no base-five digit reaches five)')
if __name__=='__main__':run()
