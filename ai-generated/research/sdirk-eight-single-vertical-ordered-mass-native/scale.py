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
 f=ns['original'](phase,True);s=ns['original'](phase,False);ref=old.literal_pencil(g,P(phase),V,A)
 for j,w in [(0,2),(1,0)]:
  assert (P(-8)*det(f[j])-g**9*det(ref[w])).d=={} and det(f[j])==det(s[j])
 f0,f1=det(f[0]),det(f[1])
 assert max(k[2]for k in f0.d)==max(k[2]for k in f1.d)==1
 cross=f1.slice_a(0)*f0.slice_a(1)-f0.slice_a(0)*f1.slice_a(1)
 assert max(k[1]for k in cross.d)==12
 t=DenominatorExponent;old.S=t
 matrix=lambda v,a: old.literal_pencil(t(0),t(phase),t(v,is_exponent=True),t(a,is_exponent=True))
 assert det(matrix(1,0)[0]).n==168 and det(matrix(0,1)[0]).n==21
 print('phase',phase,': both determinant pairs have identical affine signed/ordinary polynomials and scale -g^9/8; resultant degree 12; plain mass denominator W^168 D_a^21.')
