import io,contextlib,sys
from pathlib import Path
import certify
n='SDIRK9SixLiveTwoAnchors';home=Path(__file__).resolve().parent;dest=home.parents[1]/'lean/RKCert/ReviewedNative'/(n+'.lean')
def build():
 s='''module

public import Init

/-! All 156 pointwise polynomial Bezout checks on twelve distinct inputs; degrees are at most eleven. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9SixLiveTwoAnchors
set_option maxRecDepth 3000
set_option maxHeartbeats 3000000
def hor (c : List Nat) (t p : Nat) : Nat := c.foldr (fun k v => (k+t*v)%p) 0
structure BZ where
  f : List Nat
  j : List Nat
  u : List Nat
  v : List Nat
def ok (p : Nat) (a : BZ) : Bool :=
  (List.range 12).all (fun t => (hor a.f t p * hor a.u t p + hor a.j t p * hor a.v t p)%p == 1)
'''
 for p,q in [(1823,499),(1847,1365)]:
  with contextlib.redirect_stdout(io.StringIO()):cert=certify.place(p,q)
  for i in range(6):
   cc=cert[i*13:i*13+13]
   for f,j,u,v in cc:assert len(f)==len(j)==7 and len(u)<=6 and len(v)<=6
   s+=f'def block{p}_{i} : List BZ := [\n' + ',\n'.join('  ⟨'+', '.join(str(v)for v in row)+'⟩'for row in cc)+']\n'
   s+=f'theorem anchor{p}_{i} : block{p}_{i}.all (ok {p}) = true := by decide\n'
 s+='end RKCert.Portable.'+n+'\nend\n'
 if '--emit' in sys.argv:dest.write_text(s)
 else:assert s==dest.read_text()
 print('156 degree-at-most-eleven Bezout identities; twelve distinct inputs checked in each of twelve blocks')
if __name__=='__main__':build()
