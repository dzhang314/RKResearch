"""Generate or check the portable pure-Nat finite arithmetic consumer."""
from pathlib import Path
import json,sys
D=Path(__file__).resolve().parent;N='SDIRK8DepthNineSixOuterClocks'
def src():
 a=json.loads((D/'controls.json').read_text());s='module\n\npublic import Init\n\n@[expose] public section\nnamespace RKCert.Portable.'+N+'\n\n'
 s+='set_option maxRecDepth 12000\nset_option maxHeartbeats 2000000\nset_option exponentiation.threshold 2048\n\n'
 s+='def mask (xs : List Nat) : Nat := xs.foldl (fun acc n => acc ||| (acc <<< n)) 1\n\n'
 expr=[]
 for r in a:
  expr.append('('+' &&& '.join('mask ['+','.join(map(str,ds))+']'for p,ds in r['pats'])+') = 1 + 2^'+str(r['n']))
 s+='theorem allFiveFactorDegreeCovers : '+ ' ∧ '.join(expr)+' := by decide\n\n'
 expr=[]
 for r in a:
  for p,x,y,(u,v,k) in r['rows']:
   sig,pi=(x,y)if r['i']==r['j']else(0,p-1)
   assert k==(u*u+sig*u*v+pi*v*v)%p and k
   expr.append('('+str(u)+'^2 + '+str(sig)+' * '+str(u)+' * '+str(v)+' + '+str(pi)+' * '+str(v)+'^2) % '+str(p)+' = '+str(k))
 s+='theorem allTenTrueFourthNorms : '+' ∧ '.join(expr)+' := by decide\n\nend RKCert.Portable.'+N+'\n\n'
 return s+''.join('#print axioms RKCert.Portable.'+N+'.'+n+'\n'for n in('allFiveFactorDegreeCovers','allTenTrueFourthNorms'))
if __name__=='__main__':
 f=D.parents[1]/'lean/RKCert/ReviewedNative'/(N+'.lean');s=src()
 if '--emit'in sys.argv:f.write_text(s)
 else:assert s==f.read_text()
 print('kernel source: five complete original irreducibility subset-degree intersections and ten nonzero true fourth norms')
