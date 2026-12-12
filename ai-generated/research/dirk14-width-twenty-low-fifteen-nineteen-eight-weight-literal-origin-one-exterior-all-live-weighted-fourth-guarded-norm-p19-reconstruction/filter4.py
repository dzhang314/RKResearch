#!/usr/bin/env python3
"""Separate, unrun degree-four residue gcd action; never scans roots."""
import hashlib
import json
import re
from pathlib import Path
import sys

from flint import fmpz_mod_poly_ctx

P=19
CAP=6780
sha=lambda data:hashlib.sha256(data).hexdigest()


def powmod(z,n,f,K):
    value=K([1])
    while n:
        if n%2:
            value=value*z % f
        n//=2
        if n:
            z=z*z % f
    return value


def main(argv):
    assert len(argv)==3 and re.fullmatch(r"[0-9a-f]{64}",argv[2])
    b=Path(argv[1]).read_bytes()
    assert sha(b)==argv[2]
    report=[json.loads(l[15:]) for l in b.decode("ascii").splitlines() if l.startswith("reconstruction ")]
    data=[json.loads(l[13:]) for l in b.decode("ascii").splitlines() if l.startswith("coefficients ")]
    assert len(report)==len(data)==1
    a=data[0]; m=report[0]
    assert 1<=len(a)<=CAP+1 and all(type(x) is int and 0<=x<P for x in a)
    assert a[-1]!=0 and a[0]!=0
    payload=json.dumps(a,ensure_ascii=True,separators=(",",":")).encode("ascii")
    assert sha(payload)==m["norm_sha256"] and m["degree"]==len(a)-1
    assert m["constant"]==a[0] and m["leader"]==a[-1]
    assert m["grid"]==P**3 and m["cubic_representatives"]==2280
    K=fmpz_mod_poly_ctx(P)
    X=K.gen()
    f=K(a)
    if f.degree()==0:
        h=K([1])
    else:
        z=X%f
        g2=None
        for m0 in range(1,5):
            z=powmod(z,P,f,K)
            if m0==2:
                g2=f.gcd(z-X)
        assert g2 is not None and not g2.is_zero()
        g4=f.gcd(z-X)
        h,rem=divmod(g4,g2)
        assert rem.is_zero() and not h.is_zero()
    assert h[h.degree()]==1 and h.degree()%4==0
    assert h.gcd(h.derivative()).degree()==0
    vals=[int(h[i]) for i in range(h.degree()+1)]
    print("input reconstruction stdout "+argv[2])
    print("quartic residue gcd product degree",h.degree(),"distinct irreducible degree-four factors",h.degree()//4)
    print("quartic product coefficients "+json.dumps(vals,separators=(",",":")))
    print("No factorization or root scan performed.")


if __name__=="__main__":
    main(sys.argv)
