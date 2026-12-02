from pathlib import Path
import json,sys
name='SDIRK9ThirdFreeMatchCover';dest=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative'/(name+'.lean');d=json.loads(Path(__file__).resolve().with_name('fibre-data.json').read_text())
s='''module

public import Init

/-! Finite double-match units and exact degree arithmetic, not a native physical reduction. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdFreeMatchCover
def product (p : Nat) (v : List Nat) := v.foldl (fun a b => a*b%p) 1
'''
for ps,ob in sorted(d.items(),key=lambda p:int(p[0])):
 v=ob['double'];s+=f'theorem double{ps} : product {ps} {[v["slope"],v["sc"]]+v["values"]} ≠ 0 := by decide\n'
 for ci,a in enumerate(ob['cases']):
  i,j=a['full'][0];A,B=len(a['raw'][i][0])-1,len(a['raw'][j][0])-1;degs=[len(k['f'])-1 for k in a['parts']];s+=f'theorem cover{ps}_{ci} : 4 * ({A} + {B} : Nat) - 16 = {a["degs"][0]} ∧ ({degs} : List Nat).sum = {sum(degs)} := by decide\n'
s+='end RKCert.Portable.'+name+'\nend\n'
if '--emit'in sys.argv:dest.write_text(s)
else:assert dest.read_text()==s
print('two 12-term physical-unit products and ten full projection-degree/component sums')
