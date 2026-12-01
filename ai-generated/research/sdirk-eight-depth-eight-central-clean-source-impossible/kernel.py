"""No-carry stock receipts for all nine b*n=w identities and the failed square in each field."""
from pathlib import Path
import sys,json
from flint import fmpz_poly as Z,nmod_poly as F
D=Path(__file__).resolve().parent;n='SDIRK8DepthEightCentralCleanSource';S='module\n\npublic import Init\n\n@[expose] public section\nnamespace RKCert.Portable.'+n+'\n\n';base=10**9;nm=[]
def pack(z):
 v=0
 for a in reversed(list(z)):v=v*base+int(a)
 return '0x'+format(v,'x')
def verify(st,p,mod,jobs,residual):
 global S
 G=F(mod,p);src=[(F(a,p),F(b,p))for a,b in jobs];r=F(residual,p);q,rem=divmod(sum((a*b for a,b in src),F([],p))-r,G);assert rem.is_zero()
 toZ=lambda z:Z(list(map(int,z)));plus=-q;minus=-r;co=sum((toZ(a)*toZ(b)for a,b in src),Z([]))+toZ(plus)*toZ(G)+toZ(minus);assert all(0<=a<base and a%p==0 for a in co)
 terms=[pack(a)+'*'+pack(b)for a,b in src]+[pack(plus)+'*'+pack(G),pack(minus)]
 S+='def '+st+' : Bool := ('+' + '.join(terms)+' : Nat) == '+str(p)+'*'+pack(co//p)+'\n';nm.append(st)
for i,rec in enumerate(json.loads((D/'places.json').read_text())):
 p=rec['p'];g=rec['workField'];assert F(g,p).factor()[1]==[(F(g,p),1)]
 for j in range(1,10):
  verify('source'+str(i)+'_'+str(j),p,g,[(rec['b'][j],rec['n'][j])],rec['w'][j])
 r=rec['square'];assert len(r)<=len(g)-1 and r and r[0]!=0;verify('square'+str(i),p,g,list(zip(rec['w'][1:],rec['n'][1:])),r)
 S+='def nonzero'+str(i)+' : Bool := ('+pack(r)+' : Nat) % '+str(base)+' != 0\n';nm.append('nonzero'+str(i))
S+='\ntheorem allCleanCentralSquareReceipts : ('+' &&\n    '.join(nm)+') = true := by decide\n\nend RKCert.Portable.'+n+'\n\n#print axioms RKCert.Portable.'+n+'.allCleanCentralSquareReceipts\n';path=D.parents[1]/'lean/RKCert/ReviewedNative'/(n+'.lean')
if '--emit'in sys.argv:path.write_text(S)
else:assert S==path.read_text()
print('stock: 27 true source products; three complete reduced strict-square identities and nonzero constants')
