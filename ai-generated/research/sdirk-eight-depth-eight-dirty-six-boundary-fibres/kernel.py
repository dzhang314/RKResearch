from pathlib import Path
import json,sys
from flint import fmpz_poly as Z,nmod_poly as F
D=Path(__file__).resolve().parent;N='SDIRK8DepthEightDirtySixBoundaryFibres';base=1<<48
def pack(x):return '0x'+format(sum(int(c)*base**i for i,c in enumerate(x)),'x')
s='module\n\npublic import Init\n\n@[expose] public section\nnamespace RKCert.Portable.'+N+'\n\n'
names=[]
for i,(p,f,w)in enumerate(json.loads((D/'controls.json').read_text())):
 f=F(f,p);w=F(w,p);u,a,b=w.xgcd(f);assert u.is_one();r=Z(list(map(int,a)))*Z(list(map(int,w)))+Z(list(map(int,b)))*Z(list(map(int,f)))+(p-1);assert all(0<=int(y)<base and int(y)%p==0 for y in r)
 nm='unit'+str(i);names.append(nm);s+='def '+nm+' : Bool :=\n  (('+pack(a)+' * '+pack(w)+' + '+pack(b)+' * '+pack(f)+' + '+str(p-1)+' : Nat) == '+str(p)+' * '+pack(r//p)+')\n\n'
s+='theorem allTwelveDirtyBoundaryUnits : ('+' &&\n    '.join(names)+') = true := by decide\n\nend RKCert.Portable.'+N+'\n\n#print axioms RKCert.Portable.'+N+'.allTwelveDirtyBoundaryUnits\n'
path=D.parents[1]/'lean/RKCert/ReviewedNative'/(N+'.lean')
if '--emit'in sys.argv:path.write_text(s)
else:assert path.read_text()==s
print('twelve complete dirty-fibre original-square gcd certificates, degree 15 or 17')
