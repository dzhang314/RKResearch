"""Low-memory positional no-carry Bezout checks, at the full final finite gcd."""
from pathlib import Path
from flint import fmpz_poly as Z,nmod_poly as F
import json,sys
N='SDIRK8DepthNineSixOuterOddRank';D=Path(__file__).resolve().parent;J=[[r['p'],r['d'],r['unit']]for r in json.loads((D/'controls.json').read_text())];B=1<<60;chunk=16
S='module\n\npublic import Init\n\n@[expose] public section\nnamespace RKCert.Portable.'+N+'\n\nset_option maxRecDepth 12000\nset_option exponentiation.threshold 2048\n\n'
S+='def packBlocks (xs : List Nat) : Nat := xs.foldl (fun n d => n * (2 ^ '+str(60*chunk)+') + d) 0\n\n'
def literal(a):
 cf=list(map(int,a));blocks=[sum(n*B**j for j,n in enumerate(cf[i:i+chunk]))for i in range(0,len(cf),chunk)]
 return 'packBlocks [\n    '+',\n    '.join('0x'+format(n,'x')for n in reversed(blocks))+']'
for i,(p,f,w)in enumerate(J):
 f,w=F(f,p),F(w,p);assert f.degree()==3041 and w.degree()<3041
 d,a,b=w.xgcd(f);assert d.is_one();t=Z(list(map(int,a)))*Z(list(map(int,w)))+Z(list(map(int,b)))*Z(list(map(int,f)))+Z([p-1])
 assert max(map(int,t))<B and all(y%p==0 for y in t)
 names=['a','w','b','f','q'];pols=[a,w,b,f,t//p]
 for nm,pol in zip(names,pols):S+='def '+nm+str(i)+' : Nat := '+literal(pol)+'\n\n'
 S+='def unit'+str(i)+' : Bool := (a'+str(i)+' * w'+str(i)+' + b'+str(i)+' * f'+str(i)+' + '+str(p-1)+' == '+str(p)+' * q'+str(i)+')\n\n'
S+='theorem bothTrueOddRankProjectionUnits : (unit0 && unit1) = true := by decide\n\nend RKCert.Portable.'+N+'\n\n#print axioms RKCert.Portable.'+N+'.bothTrueOddRankProjectionUnits\n'
f=D.parents[1]/'lean/RKCert/ReviewedNative'/(N+'.lean')
if '--emit'in sys.argv:f.write_text(S)
else:assert f.read_text()==S
print('two complete degree-3041 finite Bezout identities; exact no-carry base 2^60, 16 digits per block')
