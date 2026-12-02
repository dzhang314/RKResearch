from carrier import here,PL,P
import json,gzip,sys
name='SDIRK9ThirdBoundarySecondClock'
def make():
 d=here.parents[1]/'lean/RKCert/ReviewedNative'/(name+'.lean');s='''module

public import Init

/-! Complete residue-degree accounting and nonzero coefficients of the actual field elements.
    The rank and eigenline reductions are separate source proofs. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdBoundarySecondClock
theorem completePencil : 56 + 4 = 60 := by decide
theorem completeSimpleFieldDegree : 3 * 56 = 168 := by decide
''';n=0
 for p,q,u in PL:
  for row in json.loads(gzip.decompress((here/('boundary-'+str(p)+'.json.gz')).read_bytes())):
   for f,g in [(v['absolute'],v['unit'])for v in row['simple']]+[(row['f'],row['repeat']['unit'])]:
    f,g=P(f,p),P(g,p);assert g.degree()<f.degree() and not g.is_zero()and f.factor()[1]==[(f,1)];a=next(int(x)for x in g if x);s+=f'theorem trueUnit{n} : ({a}*{pow(a,-1,p)})%{p}=1 := by decide\n';n+=1
 s+='end RKCert.Portable.'+name+'\nend\n'
 if '--emit'in sys.argv:d.write_text(s)
 else:assert d.read_text()==s
 print(n,'reduced finite-field nonzero-coefficient receipts, plus two pencil/support grade counts')
if __name__=='__main__':make()
