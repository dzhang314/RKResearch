from pathlib import Path
from flint import nmod_poly as F,fmpz_poly as Z
import sys,json
D=Path(__file__).resolve().parent;N='SDIRK8DepthNineClockRankTwoSingleSheet';B=1<<32;rows=json.loads((D/'controls.json').read_text());s='module\n\npublic import Init\n\n@[expose] public section\nnamespace RKCert.Portable.'+N+'\n\n'
for i,(p,a,b)in enumerate(rows):
 f,w=F(a,p),F(b,p);z,c,d=w.xgcd(f);assert z.is_one();hh=lambda z:Z(list(map(int,z)));t=hh(c)*hh(w)+hh(d)*hh(f)+Z([p-1]);assert all(int(k)%p==0 for k in t)and max(map(int,t))<B;ls=[c,w,d,f,t//p];vs=['0x'+format(sum(int(c)*B**i for i,c in enumerate(z)),'x')for z in ls]
 s+='def guard'+str(i)+' : Bool := ('+vs[0]+' * '+vs[1]+' + '+vs[2]+' * '+vs[3]+' + '+str(p-1)+' == '+str(p)+' * '+vs[4]+')\n\n'
s+='theorem completeFiniteFibreGuards : (guard0 && guard1) = true := by decide\n\nend RKCert.Portable.'+N+'\n\n#print axioms RKCert.Portable.'+N+'.completeFiniteFibreGuards\n'
f=D.parents[1]/'lean/RKCert/ReviewedNative'/(N+'.lean')
if '--emit'in sys.argv:f.write_text(s)
else:assert f.read_text()==s
print('two full degree-16 finite-fibre Bezout identities; no carries in base 2^32')
