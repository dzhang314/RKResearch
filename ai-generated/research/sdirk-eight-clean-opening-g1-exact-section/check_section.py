"""Verify only the stored univariate Bézout receipt; independent of regeneration."""
import json
from math import isqrt
from pathlib import Path

d=json.loads(Path(__file__).with_name("section.json").read_text())
p,u,g=d["prime"],d["u"],d["g"]
assert (p,u,g,d["incidence_omitted_row"])==(1031,559,1,3)
assert all(p%i for i in range(2,isqrt(p)+1))
assert (u*u-2*u-1)%p==0
s=d["tensor_V_coefficients"]
h=d["doubled_incidence_V_coefficients"]
a,b=d["bezout_tensor_multiplier"],d["bezout_incidence_multiplier"]
assert [len(v) for v in (s,h,a,b)]==[19,253,252,18]
assert (s[-1],h[-1])==(405,585)
assert all(0<=v<p for f in (s,h,a,b) for v in f)
def conv(f,g,k):
    return sum(x*g[k-i] for i,x in enumerate(f) if 0<=k-i<len(g))
n=max(len(s)+len(a)-1,len(h)+len(b)-1)
assert n==270
assert [(conv(s,a,k)+conv(h,b,k))%p for k in range(n)]==[1]+[0]*(n-1)
print("PASS: 270 coefficients of S*A+I3*B=1 over F1031")
