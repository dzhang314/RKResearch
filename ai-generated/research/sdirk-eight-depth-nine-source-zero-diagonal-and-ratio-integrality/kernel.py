"""Stock arithmetic checks on the ramification-weighted orders and the finite-ratio Bézout identity."""
from pathlib import Path
import json,sys
from flint import fmpz_poly as Z,nmod_poly as F
R=Path(__file__).resolve().parent;n='SDIRK8DepthNineSourceZeroAndRatio';dst=R.parents[1]/'lean/RKCert/ReviewedNative'/(n+'.lean');d=json.loads((R/'controls.json').read_text());f=json.loads((R/'finite.json').read_text());p=d['p'];base=10**11
s='module\n\npublic import Init\n\n@[expose] public section\nnamespace RKCert.Portable.'+n+'\n\n';names=[]
vs=[[]for _ in range(4)];ns=[[]for _ in range(4)]
for c in d['flags']:
 flags=[];deg=c['d'];assert deg in (1,2,4)and 2%c['ram']==0;M=F(c['f'],p)
 for j in range(4):
  v=c['vals'][j];norm=c['norms'][j];vs[j].append(str(2*deg//c['ram'])+' * '+str(v));ns[j].append(str(norm));T=F(c['coeffs'][j],p);assert int(M.resultant(T))==norm and norm
  # Norm by integer Sylvester resultant; separate exact replay builds M from original faces.
  raw=Z(list(map(int,M))).resultant(Z(list(map(int,T))));lhs=int(raw);flags.append('(('+str(lhs)+' : Int) % '+str(p)+' == '+str(norm)+') && (0 < '+str(norm)+')')
 h='local'+str(len(names));names.append(h);s+='def '+h+' : Bool :=\n  '+' &&\n  '.join(flags)+'\n\n'
for j in range(4):
 h='order'+str(j);names.append(h);s+='def '+h+' : Bool :=\n  ('+' + '.join(vs[j])+' == 2 * '+str(d['gexp'][j])+') && (('+str(d['lc'])+' ^ '+str(d['vg'][j])+' * '+' * '.join(ns[j])+') % '+str(p)+' == '+str(d['lead'][j])+')\n\n'
def pack(poly):
 a=0
 for c in reversed(list(poly)):a=a*base+int(c)
 return '0x'+format(a,'x')
z,r,a,b=[F(f[k],p)for k in ['z','r','a','b']];c=-F([1],p);X=Z(list(map(int,a)))*Z(list(map(int,r)))+Z(list(map(int,b)))*Z(list(map(int,z)))+Z(list(map(int,c)));assert all(0<=v<base and v%p==0 for v in X)
h='finiteRatio';names.append(h);s+='def '+h+' : Bool :=\n  (('+pack(a)+' * '+pack(r)+' + '+pack(b)+' * '+pack(z)+' + '+pack(c)+' : Nat) == '+str(p)+' * '+pack(X//p)+')\n\n'
s+='theorem zeroOrdersAndFiniteRatio : ('+' && '.join(names)+') = true := by decide\n\nend RKCert.Portable.'+n+'\n\n#print axioms RKCert.Portable.'+n+'.zeroOrdersAndFiniteRatio\n'
if '--emit'in sys.argv:dst.write_text(s)
else:assert dst.read_text()==s
print('stock source checks the ramification-weighted leading terms, their finite units and the ratio leading-unit Bezout identity')
