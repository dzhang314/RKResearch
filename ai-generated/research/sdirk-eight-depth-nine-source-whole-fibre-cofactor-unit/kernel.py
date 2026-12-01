"""Compact stock checks of the entire monic gcd and all four reduced affine incidence rows on each complete place."""
from pathlib import Path
from flint import fmpz_poly as Z,nmod_poly as F
import json,sys
if hasattr(sys,"set_int_max_str_digits"):sys.set_int_max_str_digits(0)
R=Path(__file__).resolve().parent;n='SDIRK8DepthNineSourceFullCofactorUnit';dst=R.parents[1]/'lean/RKCert/ReviewedNative'/(n+'.lean');BASE=10**10
s='module\n\npublic import Init\n\n@[expose] public section\nnamespace RKCert.Portable.'+n+'\n\n';names=[]
def pack(z):
 a=0
 for t in reversed(list(z)):a=a*BASE+int(t)
 return '0x'+format(a,'x')
def zz(x):return Z(list(map(int,x)))
for d in json.loads((R/'controls.json').read_text())['phases']:
 for w in d['places']:
  p=w['p']
  for z in w['parts']:
   S,G=F(z['S'],p),F(z['G'],p);one=F([1],p);qd=S//G;assert S==G*qd and S.degree()==18
   rem=[F(x,p)%S for x in z['rows']];qr=[a//G for a in rem];assert all(G*x==y for x,y in zip(qr,rem))
   win,A,B=map(lambda k:F(z[k],p),['win','a','b']);ell=z['ell']
   chain=[([(G,qd)],S)]+[([(G,x)],y)for x,y in zip(qr,rem)]+[([(F([pow(ell,i,p)],p),x)for i,x in enumerate(qr)],win), ([(A,win),(B,qd)],one)]
   eq=[]
   for terms,target in chain:
    result=sum((zz(a)*zz(b)for a,b in terms),Z([]))+zz(-target)
    assert all(x%p==0 and 0<=x<BASE for x in result);left=' + '.join('('+pack(a)+' * '+pack(b)+')'for a,b in terms)+' + '+pack(-target)
    eq.append('((' + left + ' : Nat) == '+str(p)+' * '+pack(result//p)+')')
   name='axis'+str(len(names));names.append(name);s+='def '+name+' : Bool :=\n  '+' &&\n  '.join(eq)+'\n\n'
s+='theorem allSixteenFullFiberGCDs : ('+' &&\n    '.join(names)+') = true := by decide\n\nend RKCert.Portable.'+n+'\n\n#print axioms RKCert.Portable.'+n+'.allSixteenFullFiberGCDs\n'
if '--emit'in sys.argv:dst.write_text(s)
else:assert dst.read_text()==s
print('stock full common divisors of the degree-18 clock equation and all four reduced incidence rows on all sixteen base orientations')
