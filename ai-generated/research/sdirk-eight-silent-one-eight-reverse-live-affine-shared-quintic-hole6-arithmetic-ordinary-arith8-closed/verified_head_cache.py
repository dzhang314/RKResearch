"""Read the reusable exact guarded head only with its verified fingerprint."""
from head_verified import asg
from regular_model import C,Q
from hashlib import sha256
import gzip,json

def complete(P):
    R=P**0
    fac=P.factor()[1]
    for f,e in fac:R*=f**e
    assert R==P
    return fac

def monic(P):
    return P*pow(int(P.leading_coefficient()),-1,P.modulus())

EXPECTED_FINGERPRINT="6f98464b9fd52d531c28306c4bdd2604005daaca37ad926dc25847420ee7ba60"

def cached(path):
    d=json.load(gzip.open(path,'rt'))
    A=d['primitive']
    src=json.dumps(A,separators=(',',':')).encode('ascii')
    assert sha256(src).hexdigest()==d['fingerprint']==EXPECTED_FINGERPRINT
    R=C.from_dict({(i,0,k,0,0):Q(int(a,16),int(b,16))
                   for i,z in enumerate(A) for k,(a,b) in enumerate(z) if int(a,16)})
    assert R.degrees()==(1,0,3721,0,0)
    print("verified reusable guarded head fingerprint",EXPECTED_FINGERPRINT,flush=True)
    return R
