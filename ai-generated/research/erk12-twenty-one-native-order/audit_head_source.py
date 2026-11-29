"""External binding: compare both common-denominator integer heads to the pinned raw trace."""
from ast import literal_eval
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import gzip,json,re,sys
with gzip.open(sys.argv[1],'rb') as f: raw=f.read()
assert sha256(raw).hexdigest()=='29af679239def6849b8d7cd520987fc853464d44ec7df67fb0f451b7c6366cf7'
s=Path(__file__).with_name('HeadReplay.lean').read_text()
def read(name):return literal_eval(re.search(r'def '+name+r' : List \(List Int\) := (\[.*?\]\n)',s,re.S)[1])
T=json.loads(raw)
def coeff(e):
 p,q=e
 assert not any(map(Q,q)) and len(p)<=1
 return Q(p[0]) if p else Q(0)
for name,M,den in [('rows',T['rawA'][:9],1920),('decoder',T['forward_decoder'],2)]:
 assert [[Q(a,den) for a in r]for r in read(name)]==[[coeff(a)for a in r]for r in M]
print('immutable raw trace SHA and both exact integer numerator banks match')
