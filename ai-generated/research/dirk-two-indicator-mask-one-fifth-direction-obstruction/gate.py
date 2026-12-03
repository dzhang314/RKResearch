#!/usr/bin/env python3
"""Two-head determinant by exact expansion or degree-bounded rational checks."""
from fractions import Fraction as F
from itertools import product
from sys import argv
assert argv[1:] in ([],['direct'])
if argv[1:]==['direct']:
    def j(q,t):
        return sum(F(c,i+1)*t**(i+1) for i,c in enumerate(q))
    for a,b in product(range(-4,6),repeat=2):
        q=(0,a*b,-a-b,1)
        w=(0,)+q
        assert j(q,a)*j(w,b)-j(w,a)*j(q,b)==F(a**3*b**3*(a-b)**3,120)
else:
    def sc(u,s):return {k:s*a for k,a in u.items() if s*a}
    def add(u,v):
        out=u.copy()
        for k,a in v.items():out[k]=out.get(k,0)+a
        return {k:a for k,a in out.items() if a}
    def mul(u,v):
        out={}
        for (i,j),a in u.items():
            for (s,t),b in v.items():
                k=(i+s,j+t)
                out[k]=out.get(k,0)+a*b
        return {k:a for k,a in out.items() if a}
    def power(m,n):
        out={(0,0):1}
        for _ in range(n):out=mul(out,m)
        return out
    a,b={(1,0):1},{(0,1):1}
    q=({},mul(a,b),sc(add(a,b),-1),{(0,0):1})
    def integ(vals,t):
        ans={}
        for i,v in enumerate(vals):ans=add(ans,sc(mul(v,power(t,i+1)),F(1,i+1)))
        return ans
    ua,ub=integ(q,a),integ(q,b)
    va,vb=integ(({},)+q,a),integ(({},)+q,b)
    det=add(mul(ua,vb),sc(mul(va,ub),-1))
    want=sc(mul(power(mul(a,b),3),power(add(a,sc(b,-1)),3)),F(1,120))
    assert det==want
print('The exact cubic/quartic primitive determinant is a^3 b^3 (a-b)^3 / 120.')
