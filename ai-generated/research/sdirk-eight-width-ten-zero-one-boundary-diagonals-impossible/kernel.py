from pathlib import Path
import json,sys
D=Path(__file__).resolve().parent;rows=json.loads((D/'places.json').read_text());n='SDIRK8WidthTenZeroOneBoundaryDiagonals';u=[]
for w in rows.values():
 for r in w:
  if r['status']=='unique':
   p=r['p'];j=r['jac'];u.append('('+str(j)+' * '+str(pow(j,-1,p))+' : Nat) % '+str(p)+' = 1')
assert len(u)==4
s='module\n\npublic import Init\n\n@[expose] public section\nnamespace RKCert.Portable.'+n+'\n\ntheorem localJacobianUnits :\n    '+' ∧\n    '.join(u)+' := by decide\n\ntheorem boundaryEmbeddingCounts :\n    79 + 575 + 87 + 705 = 1446 ∧\n    (2+1+33+3) + (4+2+160+15) + (2+0+31+4) + (2+0+158+27) = 444 := by decide\n\nend RKCert.Portable.'+n+'\n'
for k in('localJacobianUnits','boundaryEmbeddingCounts'):s+='\n#print axioms RKCert.Portable.'+n+'.'+k+'\n'
dest=D.parents[1]/'lean/RKCert/ReviewedNative'/(n+'.lean')
if '--emit'in sys.argv:dest.write_text(s)
else:assert dest.read_text()==s
print('standalone kernel arithmetic: four explicit inverse residues and algebraic/real root totals')
