from pathlib import Path
import sys
n='SDIRK9SignedTwoEarlySingletons';d=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative'/(n+'.lean')
def build():
 s='''module

public import Init

/-! Two original weighted coefficient identities used before cancelling the proved nonzero true feed. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9SignedTwoEarlySingletons
def first (a u b x : Int) := 2*a*u*u*b-x*a*u*b
def third (s y x h z : Int) := s*(z+(h-2*x)*y)
def I : List Int := [-2,-1,0,1,2]
theorem firstGrid : I.all (fun a => I.all (fun u => I.all (fun b => I.all (fun x =>
  first a u b x == a*u*b*(2*u-x))))) = true := by decide
theorem thirdGrid : I.all (fun s => I.all (fun y => I.all (fun x => I.all (fun h =>
  I.all (fun z => 2*third s y x h z - s*(2*h-3*x)*y == s*(2*z-x*y)))))) = true := by decide
end RKCert.Portable.SDIRK9SignedTwoEarlySingletons
end
'''
 if '--emit' in sys.argv:d.write_text(s)
 else:assert d.read_text()==s
 print('two complete bounded-degree integer coefficient grids')
if __name__=='__main__':build()
