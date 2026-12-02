from original import here
from flint import nmod_poly as P
from functools import reduce
from math import prod
import json,gzip,sys
name='SDIRK9ThirdJointSecondClockCover'
def main():
 dest=here.parents[1]/'lean/RKCert/ReviewedNative'/(name+'.lean');s='''module

public import Init

/-! Arithmetic for the original degree cap, the two residual leading units and the cubic boundary separation. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdJointSecondClockCover
def val (f : List Nat) (x p : Nat) : Nat := f.foldr (fun a v => (a+x*v)%p) 0
theorem originalCap : 12*210+60*(2+2+2+1+2)-780 = 2280 := by decide
theorem countedSupport : 464 + 24*3 = 536 := by decide
'''
 for p in (65537,786433):
  fs=[P(a,p)for a in json.loads(gzip.decompress((here/('projection-'+str(p)+'.json.gz')).read_bytes()))];g=reduce(lambda a,b:a.gcd(b),fs);f=prod((q for q,e in g.factor()[1]if e==24),start=P([1],p));r=g
  for i in range(24):r,v=divmod(r,f);assert v.is_zero()
  cf=lambda f:list(map(int,f));h,a,b=f.xgcd(r%f);assert h.is_one();v=int(fs[2].leading_coefficient());s+=f'theorem leading{p} : ({v}*{pow(v,-1,p)})%{p} = 1 := by decide\n';d=max((f*a).degree(),((r%f)*b).degree())
  for i in range(d+1):s+=f'theorem boundary{p}_{i} : (val {cf(f)} {i} {p} * val {cf(a)} {i} {p} + val {cf(r%f)} {i} {p} * val {cf(b)} {i} {p})%{p} = 1 := by decide\n'
 s+='end RKCert.Portable.'+name+'\nend\n'
 if '--emit'in sys.argv:dest.write_text(s)
 else:assert dest.read_text()==s
 print('original cap, counted support, two proved modular leading units, full finite cubic versus simplified residual resultant:',s.count('\ntheorem '),'portable arithmetic checks')
if __name__=='__main__':main()
