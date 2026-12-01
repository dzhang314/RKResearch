"""Lossless exact two complete fourth-coprimality receipts, not fingerprints."""
from pathlib import Path
from flint import fmpz_poly as Z,nmod_poly as F
import sys,json
D=Path(__file__).resolve().parent;N='SDIRK8WidthTenGlobalTableauCount';rec=json.loads((D/'controls.json').read_text())
def pack(w):
 m=0
 for a in reversed(list(w)):m=m*10**10+int(a)
 return hex(m)
s='module\n\npublic import Init\n\n@[expose] public section\nnamespace RKCert.Portable.'+N+'\n\n'
for i,r in enumerate(rec):
 p=r['p'];f=F(r['f'],p);u=F(r['w'],p);v,a,b=u.xgcd(f);assert v.is_one()and f.degree()==540;t=Z(list(map(int,a)))*Z(list(map(int,u)))+Z(list(map(int,b)))*Z(list(map(int,f)))+Z([p-1]);assert all(0<=c<10**10 and not c%p for c in t)
 s+='def unit'+str(i)+' : Bool := (('+pack(a)+' * '+pack(u)+' + '+pack(b)+' * '+pack(f)+' + '+str(p-1)+' : Nat) == '+str(p)+' * '+pack(t//p)+')\n'
s+='\ntheorem boundArithmetic : 2151360 + 34776 + 10585 + 387362 = 176401 + 1182458 + 884052 + 6 * 56862 ∧ 2 * 56862 = 113724 ∧ 270 * 79 + 918 * 43 = 60804 ∧ 2 * 60804 = 121608 := by decide\n'
s+='\ntheorem bothCompleteRegularSections : (unit0 && unit1) = true := by decide\n\nend RKCert.Portable.'+N+'\n\n#print axioms RKCert.Portable.'+N+'.bothCompleteRegularSections\n#print axioms RKCert.Portable.'+N+'.boundArithmetic\n'
dest=D.parents[1]/'lean/RKCert/ReviewedNative'/(N+'.lean')
if '--emit'in sys.argv:dest.write_text(s)
else:assert dest.read_text()==s
print('kernel source: two entire degree-540 section Bezout identities, losslessly packed without carries; projective and mixed-volume bound arithmetic')
