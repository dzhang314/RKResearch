from pathlib import Path
import json,sys
D=Path(__file__).resolve().parent;N='SDIRK8DepthNineHalfDiagonal';r=json.loads((D/'controls.json').read_text())
s='module\n\npublic import Init\n\n@[expose] public section\nnamespace RKCert.Portable.'+N+'\n\n'
s+='def mask (xs : List Nat) : Nat := xs.foldl (fun acc n => acc ||| (acc <<< n)) 1\n\n'
s+='theorem onlyTrivialFactorDegrees : ('+' &&& '.join('mask ['+','.join(map(str,a))+']'for a in r['pat'])+') = 1 + 2^144 := by decide\n\n'
expr=[]
for p,x,y,(a,b)in r['places']:
 n=(a*a+x*a*b+y*b*b)%p;assert n;expr.append('('+str(a)+'^2 + '+str(x)+' * '+str(a)+' * '+str(b)+' + '+str(y)+' * '+str(b)+'^2) % '+str(p)+' = '+str(n))
s+='theorem bothTrueFourthNorms : '+ ' ∧ '.join(expr)+' := by decide\n\nend RKCert.Portable.'+N+'\n\n'+''.join('#print axioms RKCert.Portable.'+N+'.'+x+'\n'for x in('onlyTrivialFactorDegrees','bothTrueFourthNorms'))
f=D.parents[1]/'lean/RKCert/ReviewedNative'/(N+'.lean')
if '--emit'in sys.argv:f.write_text(s)
else:assert s==f.read_text()
print('kernel source: four complete subset-degree masks and both true ordered-root norms')
