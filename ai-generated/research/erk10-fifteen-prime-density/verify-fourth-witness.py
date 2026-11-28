#!/usr/bin/env python3
"""Exact finite/Galois receipts for the fourth fixed ERK10 coefficient field."""
from collections import Counter
from contextlib import redirect_stdout
from fractions import Fraction as F
from io import StringIO
from itertools import permutations, product
from pathlib import Path
import json, runpy, sys
import sympy as S

here = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent
with redirect_stdout(StringIO()):
    old = runpy.run_path(str(here / 'verify-third-witness.py'))
x = old['x']
data = json.loads((here.parent/'erk10-fifteen-q3'/'literal-q3.json').read_text())
U = list(map(F,data['relations']['R']))
assert len(U)==4 and U[-1]==1
assert [[F(z) for z in r] for r in data['relations']['g']]==[[U[1],U[2],1],[U[2],1,0],[1,0,0]]
M = [[[F(z) for z in a] for a in j] for j in data['relations']['a']]
assert all(not any(a[1]) for a in M)
assert M[2]==[[1,0,0],[0,0,0]]
H0,H1 = (S.Poly(sum(e*x**j for j,e in enumerate(a[0])),x,domain=S.QQ) for a in M[:2])
CU = S.Poly(sum(e*x**j for j,e in enumerate(U)),x,domain=S.QQ)
HH=(H1**2-4*H0)%CU

def red(a,p):
    a=F(a)
    return a.numerator*pow(a.denominator,-1,p)%p

def poly_at(v,r,modulus):
    out=0
    for q in reversed(v):
        out=(r*out+q)%modulus
    return out

def local(poly,p):
    return S.Poly(sum(red(poly.nth(j),p)*x**j for j in range(poly.degree()+1)),x,modulus=p)

def char(a,p):
    return old['nonsquare'](a,p)

def sign_profile(poly, p):
    g=local(poly,p)
    assert g.degree()==poly.degree() and g.gcd(g.diff()).degree()==0
    return [int(g.eval(j))%p for j in range(p)]

bits_seen={}
for p,required in ((19,'01101011'),(29,'01101001'),(31,'10101011'),(41,'11111111'),
                   (43,'01001110'),(47,'00110000'),(53,'10101000'),(59,'01100011')):
    n=S.Poly(old['N'],x,modulus=p).monic()
    d,s,q,h=old['head'](p)
    u=local(CU,p)
    assert n.gcd(n.diff()).degree()==d.gcd(d.diff()).degree()==u.gcd(u.diff()).degree()==0
    row=[int(n.discriminant())%p,old['norm'](n,S.Poly(old['T'],x,modulus=p),p),
         int(d.discriminant())%p,old['norm'](d,h,p),3,7,
         int(u.discriminant())%p,old['norm'](u,local(HH,p),p)]
    text=''.join(str(char(a,p)) for a in row)
    assert text==required
    k=int(text,2)
    while k and k.bit_length() in bits_seen:
        k^=bits_seen[k.bit_length()]
    assert k
    bits_seen[k.bit_length()]=k
    print(p,row,text)
assert len(bits_seen)==8
print('Rank over F2:',len(bits_seen))

vals=sign_profile(CU,29)
roots=[i for i,v in enumerate(vals) if v==0]
h=[red(HH.eval(r),29) for r in roots]
assert roots==[23,27,28] and h==[19,23,23] and sum(char(a,29) for a in h)==1
print('Single sign-change Frobenius:',29,roots,h)

states=[(i,j,b) for i in range(3) for j in range(3) if i!=j for b in range(2)]
counts=Counter()
types=Counter()
for perm in permutations(range(3)):
    for eps in product(range(2),repeat=3):
        act=lambda s:(perm[s[0]],perm[s[1]],s[2]^eps[s[0]])
        images=states
        for k in range(1,13):
            images=list(map(act,images))
            if any(a==b for a,b in zip(states,images)):
                counts[k]+=1
        lengths=[]
        seen=set()
        for s in states:
            if s in seen:
                continue
            j=0
            while s not in seen:
                seen.add(s)
                s=act(s)
                j+=1
            lengths.append(j)
        types[min(lengths)]+=1
assert [counts[k] for k in range(1,7)]==[7,32,15,32,7,48]
print('Fourth witness fixed embedding counts by degree 1–6:',[counts[k] for k in range(1,7)])
expected=(F(27459725363298054643,37872952896651264000), F(6199994122321,6242697216000),
          F(18736515212422303,22265110462464000),F(1))
for k in range(1,5):
    dens=1-old['complement'](lambda j:k%j==0)*F(48-counts[k],48)
    assert dens==expected[k-1]
    print(f'Specified extension degree {k}: {dens} ({float(100*dens):.9f}%)')
survival=[old['complement'](lambda j:j<=k)*F(sum(v for j,v in types.items() if j>k),48)
          for k in range(5)]
for k in range(1,5):
    f=survival[k-1]-survival[k]
    print(f'Least residue degree {k}: {f} ({float(100*f):.9f}%)')

def hensel(v,r,p,power):
    deriv=[j*q for j,q in enumerate(v)][1:]
    d=pow(poly_at(deriv,r,p),-1,p)
    step=p
    assert poly_at(v,r,p)==0
    for _ in range(1,power):
        r+=step*((-poly_at(v,r,step*p)//step)*d%p)
        step*=p
        assert poly_at(v,r,step)==0
    return r

def v_int(n,p):
    if not n:
        return float('inf')
    i=0
    while n%p==0:
        n//=p
        i+=1
    return i

def eval_tower(table,r,g,a,p,n):
    table=[[[F(z) for z in row] for row in group] for group in table]
    k=max(v_int(z.denominator,p) for group in table for row in group for z in row)
    assert k<n
    dd=p**k
    pp=p**n
    v=poly_at([poly_at([poly_at([red(z*dd,pp) for z in row],r,pp)
                       for row in group], g, pp) for group in table],a,pp)
    if v%dd:
        return (v_int(v,p)-k,None)
    return (v_int(v,p)-k,v//dd%p)

def local_placements(p,R0,g0,a0):
    n=12
    pp=p**n
    Ulocal=[red(z,pp) for z in U]
    roots=[j for j in range(p) if poly_at(Ulocal,j,p)==0]
    assert len(roots)==3
    for base in ('N','P'):
        assert not any(int(old[base].eval(j))%p==0 for j in range(p))
    assert char(7,p)==1
    outcomes={}
    for r0,g0x in permutations(roots,2):
        r=hensel(Ulocal,r0,p,n)
        g=hensel(Ulocal,g0x,p,n)
        h=[poly_at([red(F(q),pp) for q in a[0]],r,pp) for a in M]
        for a0x in range(p):
            if poly_at(h,a0x,p)!=0:
                continue
            a=hensel(h,a0x,p,n)
            bush=eval_tower(data['normalized_order11_bush_defect'],r,g,a,p,n)
            coefs=[eval_tower(v,r,g,a,p,n)
                   for v in [*(v for row in data['A'] for v in row),*data['b']]]
            integrality=min(q[0] for q in coefs)
            assert bush[0]<n
            outcomes[(r0,g0x,a0x)]=(integrality,bush[0],bush[1])
    print('Hensel embeddings (all coefficient min-v, bush-v, bush residue):',p,outcomes)
    assert (R0,g0,a0) in outcomes
    return outcomes

a=local_placements(179,83,42,111)
b=local_placements(263,123,21,44)
assert a[(83,42,111)][1]<12 and b[(123,21,44)][1]<12
assert len(a)==12 and all(rows[0]<0 for rows in a.values())
assert a[(83,42,111)]==(-1,0,85)
assert len(b)==4 and b[(123,21,44)]==(0,0,161)
