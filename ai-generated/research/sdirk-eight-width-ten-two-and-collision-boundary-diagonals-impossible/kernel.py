from pathlib import Path
import json,sys
D=Path(__file__).resolve().parent;rows=json.loads((D/'places.json').read_text());n='SDIRK8WidthTenTwoAndCollisionDiagonals';u=[]
for w in rows.values():
 for r in w:
  if r['status']=='unique':
   p=r['p'];j=r['jac'];u.append('('+str(j)+' * '+str(pow(j,-1,p))+' : Nat) % '+str(p)+' = 1')
assert len(u)==6
s='module\n\npublic import Init\n\n@[expose] public section\nnamespace RKCert.Portable.'+n+'\n\ntheorem localJacobianUnits :\n    '+' ∧\n    '.join(u)+' := by decide\n\ntheorem boundaryEmbeddingCounts :\n    75 + 563 + 70 + 180 + 284 + 728 = 1900 ∧\n    (2+0+35+6) + (0+0+141+42) + (1+0+23+12) + (1+0+53+22) + (1+1+57+11) + (3+1+113+19) = 544 := by decide\n\nend RKCert.Portable.'+n+'\n'
for k in('localJacobianUnits','boundaryEmbeddingCounts'):s+='\n#print axioms RKCert.Portable.'+n+'.'+k+'\n'
dest=D.parents[1]/'lean/RKCert/ReviewedNative'/(n+'.lean')
if '--emit'in sys.argv:dest.write_text(s)
else:assert dest.read_text()==s
print('standalone kernel arithmetic: six explicit inverse residues and algebraic/real root totals')
