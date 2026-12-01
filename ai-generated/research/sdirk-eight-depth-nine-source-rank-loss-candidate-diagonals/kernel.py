"""Stock checks of two complete cofactor norm gcds: exact no-carry arithmetic on residue coefficient vectors."""
from pathlib import Path
from flint import fmpz_poly as Z,nmod_poly as F
from functools import reduce
import json,sys
R=Path(__file__).resolve().parent;n='SDIRK8DepthNineSourceRankLossCandidates';out=R.parents[1]/'lean/RKCert/ReviewedNative'/(n+'.lean')
d=json.loads((R/'controls.json').read_text());s='module\n\npublic import Init\n\n@[expose] public section\nnamespace RKCert.Portable.'+n+'\n\n';BASE=10**10
def pack(z):
 a=0
 for t in reversed(list(z)):a=a*BASE+int(t)
 return '0x'+format(a,'x')
names=[]
for w in d['places']:
 p=w['p'];i=len(names);mu=F(w['mu'],p);G=F([0,1],p)**140
 for t in d['factors']:G*=F([a%p for a in t['f']],p)**t['multiplicity']
 assert G==mu and G.degree()==620
 qs=list(map(lambda z:F(z,p),w['quot']));rs=list(map(lambda z:F(z,p),w['norms']));A,B=[F(z,p)for z in w['bez']];V=F(w['V'],p);one=F([1],p)
 tests=[([(G,q)],r)for q,r in zip(qs,rs)]+[([(F([w['ell']],p),qs[2]),(one,qs[1])],V),([(A,qs[0]),(B,V)],one)]
 def coeff(z):return Z(list(map(int,z)))
 def eq(items,target):
  z=sum((coeff(x)*coeff(y)for x,y in items),Z([]))+coeff(-target)
  assert all(0<=int(a)<BASE and a%p==0 for a in z)
  left=' + '.join('('+pack(x)+' * '+pack(y)+')'for x,y in items)+' + '+pack(-target)
  return '('+left+' : Nat) == '+str(p)+' * '+pack(z//p)
 name='full'+str(p);names.append(name);s+='def '+name+' : Bool :=\n  '+' &&\n  '.join('('+eq(x,y)+')'for x,y in tests)+'\n\n'
s+='theorem bothFullNormGCDs : ('+' && '.join(names)+') = true := by decide\n\nend RKCert.Portable.'+n+'\n\n#print axioms RKCert.Portable.'+n+'.bothFullNormGCDs\n'
if '--emit'in sys.argv:out.write_text(s)
else:assert out.read_text()==s
print('stock full dense reductions: six complete norm-divisor products, two quotient combinations and their two coprime Bezout identities')
