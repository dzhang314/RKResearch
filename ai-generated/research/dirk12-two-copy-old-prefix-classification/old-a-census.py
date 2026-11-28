#!/usr/bin/env python3
"""All regular old donor parameters allowed by the full no-overdraft lemma."""
from runpy import run_path
from pathlib import Path
from fractions import Fraction as Q
from itertools import combinations,product
from math import prod,gcd,lcm
import json
from tangent import strip,s_pr
N=run_path(str(Path(__file__).with_name('tangent-normal-unit-census.py')))
D=tuple(i for i in range(8) if i!=6)
E=N['valuation_bounds']()
M=tuple(sign*prod(p**u for p,u in zip(s_pr,n,strict=True))
        for n in product(*(range(e+1) for e in E)) for sign in (1,-1))
seen=set()
allpass=[]
for i,j in combinations(D,2):
    for k in M:
        for l in M:
            for m,n in N['solve'](i,j,k,l):
                if n<=0 or gcd(m,n)!=1 or (m,n) in seen:continue
                seen.add((m,n))
                vals=tuple(N['at'](i,m,n) for i in D)
                if any(strip(v)!=1 for v in vals):continue
                allpass.append(Q(m,n));print(Q(m,n),vals,flush=True)
allpass.sort()
print('tested primitive solutions',len(seen),'possible old a',len(allpass))
sums=sorted({(5*a*a-3*a)/(2*a-1) for a in allpass})
print('a',*[str(a) for a in allpass],flush=True)
print('S=t+s',*[str(a) for a in sums],len(sums),flush=True)
Path('old-a-candidates.json').write_text(json.dumps({'a':list(map(str,allpass)), 'S':list(map(str,sums))},separators=(',',':'))+'\n')
