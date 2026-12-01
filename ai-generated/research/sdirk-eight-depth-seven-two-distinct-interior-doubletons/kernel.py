from pathlib import Path
from itertools import combinations
import json,os
R=Path(__file__).resolve().parent;D=json.loads((R.parent/'sdirk-eight-ten-stage-depth-seven-finite-real-diagonals/candidates.json').read_text());u=sorted(D['realCertificates'],key=lambda s:int(s[1:]));nine=1<<u.index('d9');S=tuple(combinations(range(1,7),4));M=tuple(combinations(range(1,7),5));mask=lambda l:sum(1<<i for i in l);r=lambda q:sum(1<<u.index(k) for k in q if k in u);table=[(a,b,c,d,r(D['rawResultantFactorization'][''.join(map(str,(a,b,c,d)))])) for a,b,c,d in S];cases=[(mask(q),mask(q)) for q in M]+[(mask(q),mask((*q,i))) for q in S for i in range(1,7) if i not in q]
fn='SDIRK8TwoDistinctInteriorDoubletons';s='''module

public import Init

@[expose] public section
namespace RKCert.Portable.SDIRK8TwoDistinctInteriorDoubletons
/-- A true singleton is needed at each averaging cut. Marked sites need only be monochromatic. -/
def hit (s i : Nat) : Bool := (s &&& (1 <<< i)) != 0
def between (s a b : Nat) : Bool := (List.range 7).any fun k => hit s k && decide (a < k ∧ k < b)
''';s+='def quartets : List (Nat × Nat × Nat × Nat × Nat) := ['+','.join('('+','.join(map(str,t))+')' for t in table)+']\n';s+='def cases : List (Nat × Nat) := ['+','.join('('+','.join(map(str,t))+')' for t in cases)+']\n';s+='''def survivor (cut mk : Nat) : Nat := quartets.foldl (fun acc (a,b,c,d,f) =>
  if [a,b,c,d].all (hit mk) && between cut a c && between cut b d then acc &&& f else acc) 1023
''';s+=f'theorem allTrueCutRoles : cases.length=36 ∧ cases.all (fun (s,m) => survivor s m == {nine}) = true := by decide\n';s+='end RKCert.Portable.SDIRK8TwoDistinctInteriorDoubletons\n';out=R.parents[1]/'lean/RKCert/ReviewedNative'/(fn+'.lean');
if os.getenv('RK8_EMIT')=='1':out.write_text(s)
else:assert out.read_text()==s
