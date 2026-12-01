from pathlib import Path
import json,sys
from flint import fmpz_poly as Z,nmod_poly as F
D=Path(__file__).resolve().parent;N='SDIRK8DepthNineQuarticSmallRank';B=1<<40
def pack(z):return '0x'+format(sum(int(y)*B**i for i,y in enumerate(z)),'x')
out='module\n\npublic import Init\n\n@[expose] public section\nnamespace RKCert.Portable.'+N+'\n\n'
for i,s in enumerate(json.loads((D/'controls.json').read_text())):
 p=s['p'];a=F(s['d'],p);b=F(s['w'],p);assert a.degree()==267 and F(s['z'],p)%a==b;d,u,v=a.xgcd(b);assert d.is_one();f=lambda x:Z(list(map(int,x)));r=f(u)*f(a)+f(v)*f(b)+(p-1);assert all(0<=n<B and n%p==0 for n in r)
 out+='def unit'+str(i)+' : Bool := (('+pack(u)+' * '+pack(a)+' + '+pack(v)+' * '+pack(b)+' + '+str(p-1)+' : Nat) == '+str(p)+' * '+pack(r//p)+')\n\n'
out+='theorem bothStrictSmallCurveUnits : (unit0 && unit1) = true := by decide\n\nend RKCert.Portable.'+N+'\n\n#print axioms RKCert.Portable.'+N+'.bothStrictSmallCurveUnits\n'
f=D.parents[1]/'lean/RKCert/ReviewedNative'/(N+'.lean')
if '--emit'in sys.argv:f.write_text(out)
else:assert f.read_text()==out
print('two lossless entire degree-267 strict small-curve Bezout units, base 2^40')
