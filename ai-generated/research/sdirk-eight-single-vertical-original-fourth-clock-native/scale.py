"""Check exact polynomial normalizations and calculate the physical-ratio denominator trace."""
from pathlib import Path
from hashlib import sha256
from importlib.util import spec_from_file_location,module_from_spec
import os,sys
R=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
sys.path.insert(0,str(R/'sdirk-eight-single-vertical-original-spectrum-native'))
from cells import mathdata
ns=mathdata(R/'sdirk-eight-nine-chain-one-sided-clock-eliminants-native',R/'sdirk-eight-nine-chain-single-vertical-unique-parameters')
P,g,V,A=[ns[k]for k in ('P','G','V','A')]
src=R/'scalar-fibre-complete-reduction/independent.py'
assert sha256(src.read_bytes()).hexdigest()=='49c3231088c64a01313c336fb9a3dceb7d704fc2e262130e95e488ab9f72a4c0'
spec=spec_from_file_location('old',src);old=module_from_spec(spec);spec.loader.exec_module(old)
def det(T):return T[0][0]*T[1][1]-T[0][1]*T[1][0]
class DenominatorExponent:
 """Projective addition, subtraction, and multiplication all multiply the denominators."""
 def __init__(self,z=0,*,is_exponent=False):self.n=z.n if isinstance(z,DenominatorExponent)else (z if is_exponent else 0)
 def __mul__(self,z):return DenominatorExponent(self.n+DenominatorExponent(z).n,is_exponent=True)
 __add__=__mul__;__sub__=__mul__;__rmul__=__mul__;__radd__=__mul__;__rsub__=__mul__
 def __neg__(self):return self
 def __pow__(self,n):return DenominatorExponent(self.n*n,is_exponent=True)
for phase in (1,2):
 old.S=P
 scale=det(ns['original'](phase,True)[0])
 signed=det(ns['original'](phase,False)[0])
 raw=det(old.literal_pencil(g,P(phase),V,A)[2])
 assert (-8*scale-g**9*raw).d=={} and scale==signed
 t=DenominatorExponent
 old.S=t
 value=lambda a:det(old.literal_pencil(t(0),t(phase),t(1,is_exponent=True),t(a))[2])
 assert value(0).n==value(1).n==168 and (value(1)-value(0)).n==336
 print('phase',phase,': front and signed strict determinants agree; -8 times the native polynomial is g^9 times the normalized polynomial; denominator exponents 168 per endpoint, 336 in the slope.')
