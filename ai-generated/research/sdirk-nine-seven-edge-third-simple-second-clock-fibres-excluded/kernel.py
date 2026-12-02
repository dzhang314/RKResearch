from tangent import here,PL
from flint import nmod_poly as P
import json,gzip,sys
name='SDIRK9ThirdSimpleSecondClockFibres'
def make():
 dest=here.parents[1]/'lean/RKCert/ReviewedNative'/(name+'.lean');s='''module

public import Init

/-! Nonzero coefficients of the reduced true finite and fourth-Laurent Gram values.
    Irreducibility and the physical reductions are checked separately. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdSimpleSecondClockFibres
theorem simpleSupport : 404+60=464 := by decide
''';n=0
 for p,_,_ in PL:
  for t in json.loads(gzip.decompress((here/('fibre-'+str(p)+'.json.gz')).read_bytes())):
   h=P(t['f'],p);v=P(t['unit'],p);assert v.degree()<h.degree()and h.factor()[1]==[(h,1)];i=next(k for k,c in enumerate(v)if c);a=int(v[i]);s+=f'theorem coefficient{n} : ({a}*{pow(a,-1,p)})%{p}=1 := by decide\n';n+=1
 s+='end RKCert.Portable.'+name+'\nend\n'
 if '--emit'in sys.argv:dest.write_text(s)
 else:assert dest.read_text()==s
 print(n,'reduced residue-field determinant unit coefficient witnesses and the 404+60 degree accounting')
if __name__=='__main__':make()
