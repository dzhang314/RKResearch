#!/usr/bin/env python3
"""Independent reduced-denominator, Bézout, and local selection checks."""
from fractions import Fraction as Q
from functools import reduce
from itertools import combinations
from math import factorial, gcd, lcm
from pathlib import Path
import json
import sys

W = Path(__file__).resolve().parent
files = ('earlier-rational17', 'tableau17-late-zero', 'local13-23', 'local17')
S = (2, 3, 5, 7, 11)
outside_old = (13, 17, 19, 23, 151)
N = factorial(12)

def bez(a, b):
    """Return d>=0, u, v with u*a+v*b=d=gcd(a,b)."""
    if not b:
        return abs(a), int(a >= 0) * 2 - 1, 0
    q, r = divmod(a,b)
    d,u,v=bez(b,r)
    return d,v,u-q*v

def spfree(n):
    for p in S:
        while n % p == 0:
            n //= p
    return n

out = {}
ds = []
for f in files:
    J = json.loads((W/(f+'.json')).read_text())
    assert J['order']==12 and J['stages']==17
    A = [[Q(x) for x in r] for r in J['A']]
    b = [Q(x) for x in J['b']]
    c = [sum(r) for r in A]
    assert len(A)==len(b)==len(c)==17 and all(len(r)==17 for r in A)
    assert c == [Q(x) for x in J['c']]
    assert not any(x for i,r in enumerate(A) for x in r[i+1:])
    assert 0==A[0][0] and 0!=A[1][1]
    D=lcm(*(v.denominator for r in A for v in r),*(v.denominator for v in b))
    assert D==J['common_denominator']>0
    dot=lambda u,v:sum(a*b for a,b in zip(u,v,strict=True))
    mul=lambda v:[dot(r,v) for r in A]
    V=[Q(1)]*17
    for _ in range(12):
        V=mul(V)
    bush=13*dot(b,[x**12 for x in c])-1
    ci9=mul([x**9 for x in c])
    mixed=130*dot(b,[x*x*y for x,y in zip(c,ci9,strict=True)])-1
    tall=factorial(13)*dot(b,V)-1
    defects=(bush,mixed,tall)
    assert tuple(Q(J['scaled_next_'+k]) for k in ('bush','mixed','tall'))==defects
    assert all(D**13%x.denominator==0 for x in defects)
    d,u,v=bez(bush.numerator,mixed.numerator)
    assert d==1==u*bush.numerator+v*mixed.numerator
    bad=[p for p in outside_old if D%p==0]
    res={str(p):[x.numerator*pow(x.denominator,-1,p)%p for x in defects]
         for p in outside_old if p not in bad}
    assert all(any(row) for row in res.values())
    claimed=J.get('unit_defects_by_prime',{})
    assert all(row==[res[p][i] for i in (0,2,1)] for p,row in claimed.items())
    ds.append(D)
    out[f]={'denominator':D,'diagonal_pair':[str(A[0][0]),str(A[1][1])],
            'old_exception_overlap':bad,'scaled_next_bush_mixed_tall':list(map(str,defects)),
            'bush_mixed_numerator_bezout':[u,v],'next_residues_bush_mixed_tall':res}
    print(f,'D digits',len(str(D)),'older-bad prime intersection',bad)
    print('  bush/mixed/tall:',*(str(e) for e in defects),'bush/mixed Bézout:',u,v)

raw=ds[0]
assert spfree(raw)==13*17**2*19*23*151
g=raw
ghist=[]
coef=[1]
for D in ds[1:]:
    k,r=divmod(D,g)
    d,u,v=bez(g,r)
    assert g % d == D % d == 0 and u*g+v*r==d
    ghist.append({'previous_gcd':g,'remainder':r,'gcd':d,'bezout_previous_gcd_and_remainder':[u,v]})
    coef=[(u-v*k)*a for a in coef]+[v]
    g=d
assert dot(ds,coef)==g==gcd(*ds)==1032727449600
assert N**3%g==0 and N**2%g!=0
assert [z['gcd'] for z in ghist]==[425197643731660800,52669099929600,1032727449600]
assert all(any(D%p for D in ds) for p in outside_old)
print('gcd chain =',*[z['gcd'] for z in ghist])
print('factorial cube quotient =',N**3//g)
print('cumulative gcd outside-factorial parts =',*[spfree(z['gcd']) for z in ghist])
minsets=[]
for k in range(1,len(ds)+1):
    for t in combinations(range(len(ds)),k):
        if spfree(gcd(*(ds[i] for i in t)))==1:
            minsets.append([files[i] for i in t])
    if minsets:
        break
print('minimal subsets among these four (by gcd criterion):',minsets)
out['gcd_steps']=ghist
out['four_denominator_gcd']=g
out['factorial_cube_quotient']=N**3//g
out['gcd_bezout_literal_denominators']=list(map(str,coef))
out['minimal_subsets']=minsets
out['old_exception_selector']={str(p):[f for f,D in zip(files,ds,strict=True) if D%p] for p in outside_old}
if len(sys.argv)>1:
    Path(sys.argv[1]).write_text(json.dumps(out,indent=2)+'\n')
